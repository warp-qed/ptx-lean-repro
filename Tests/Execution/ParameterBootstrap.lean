import Common.PTX

namespace PTX.Model.Tests.ParameterExecutionDraft

def geometry : LaunchGeometry:=⟨⟨0,0⟩,⟨2,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def thread (cta : Fin 2) : ThreadCoord geometry:=
  ⟨⟨cta,⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩

def layout (address : ByteAddress) : Option PhysicalByte:=
  if address.offset.toNat<8 then
    match address.space with
    | .kernelParam 0 0=>some ⟨0,address.offset.toNat⟩
    | .global 0=>some ⟨1,address.offset.toNat⟩
    | _=>none
  else none

def memory : MemoryEnvironment:=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,layout⟩

def attrs : MemoryAttributes:=⟨.weak,none,.generic⟩
def parameterLoad : ScalarLoad:=⟨.unsigned .w64,.param,attrs,0,⟨.immediate (.bits 64 0),0⟩⟩
def globalLoad : ScalarLoad:=⟨.unsigned .w64,.global,attrs,2,⟨.register 0,0⟩⟩
def globalStore : ScalarStore:=⟨.unsigned .w32,.global,attrs,.register 3,⟨.register 0,0⟩⟩

def program : List Instruction:=
  [⟨none,.load parameterLoad⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 1 (.special .ctaidX))⟩,
   ⟨none,.scalar (.compare .eq (.unsigned .w32) 4 none (.register 1)
     (.immediate (.bits 32 0)) none)⟩,
   ⟨some ⟨4,false⟩,.load globalLoad⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 3 (.immediate (.bits 32 1)))⟩,
   ⟨some ⟨4,true⟩,.store globalStore⟩,
   ⟨none,.scalar .exit⟩]

def oracle : Oracle:=fun _=>.scalar (.bits 64 0)
def initial : InitialMemory:=fun byte=>
  if byte.allocation=0 ∧ byte.offset=0 then .bits 1 else .bits 0

def kernel (profile : MachineProfile) : KernelLaunch:=⟨program,geometry,profile,memory,initial⟩
def execution (profile : MachineProfile) : ExecutionCandidate (kernel profile):=
  ⟨fun _=>oracle,fun _=>7⟩

theorem program_admitted : checkFoundationProgram program=.ok ():=rfl

theorem bit64_truncate (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]

def zeroAccess (t : ThreadCoord geometry) (space : AddressSpace) (value : EncodedScalar)
    (bound : value.size≤8) : MemoryAccess SymbolicByte:=
  ⟨⟨(AddressModel.directTarget (geometry.threadId t) space 0).space,(0 : BitVec 64),value.size,
    value.positive,by simpa only [show (0 : BitVec 64).toNat=0 from rfl,Nat.zero_add] using (show value.size≤2^64 by omega)⟩,value.bytes⟩

theorem zero_access (t : ThreadCoord geometry) (space : AddressSpace)
    (hs : space=.param ∨ space=.global) (value : EncodedScalar) (bound : value.size≤8)
    (align : Nat) (positive : 0<align) :
    MachineState.makeMemoryAccess memory (geometry.threadId t) space 0 value align=
      .ok (zeroAccess t space value bound) := by
  apply MachineState.makeMemoryAccess_of_valid memory (geometry.threadId t) space 0 value align
    ⟨(AddressModel.directTarget (geometry.threadId t) space 0).space,0⟩
  · rcases hs with rfl | rfl <;>
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,bit64_truncate]
  · exact positive
  · simp
  · simp
  · intro i
    rcases hs with rfl | rfl <;>
      simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
        AddressWidths.forSpace,bit64_truncate,Footprint.byteAt]
  · intro i
    have hi : i.val<8:=lt_of_lt_of_le i.isLt bound
    have hm : i.val%18446744073709551616=i.val:=Nat.mod_eq_of_lt (by omega)
    rcases hs with rfl | rfl <;>
      simp [memory,layout,Footprint.byteAt,AddressModel.directTarget,geometry,LaunchGeometry.threadId,
        BitVec.toNat_ofNat,hm,hi]


@[simp] theorem encode_size64 (v : BitVec 64) : (encodeInteger .w64 v).size=8:=rfl
@[simp] theorem encode_size32 (v : BitVec 32) : (encodeInteger .w32 v).size=4:=rfl

theorem encode_zero64 : encodeMemoryValue (.unsigned .w64) (.bits 64 0)=some (encodeInteger .w64 0):=rfl
theorem encode_one32 : encodeMemoryValue (.unsigned .w32) (.bits 32 1)=some (encodeInteger .w32 1):=rfl

def loaded (s : MachineState) (t : ThreadCoord geometry) (space : AddressSpace) (dst : Register) :
    MachineState :=
  ({(s.emitMemory geometry t
      ⟨.gpuThread (geometry.threadId t),.load,attrs,
        some (zeroAccess t space (encodeInteger .w64 0) (by decide)),none⟩).advance with
      query:=s.query+1}).write dst (.bits 64 0)

def stored (s : MachineState) (t : ThreadCoord geometry) : MachineState:=
  (s.emitMemory geometry t
    ⟨.gpuThread (geometry.threadId t),.store,attrs,none,
      some (zeroAccess t .global (encodeInteger .w32 1) (by decide))⟩).advance

theorem load_known (s : MachineState) (t : ThreadCoord geometry) (spec : ScalarLoad)
    (raw : BitVec 64) (value : Scalar) (encoded : EncodedScalar)
    (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer geometry t spec.address=.ok raw)
    (ho : oracle s.query=.scalar value) (ht : spec.type.accepts value)
    (he : encodeMemoryValue spec.type value=some encoded) (hs : encoded.size≤8)
    (hproxy : spec.attributes.proxy=.generic)
    (ha : MachineState.makeMemoryAccess memory (geometry.threadId t) spec.space raw encoded=.ok access)
    (hsem : ordinaryMemorySemanticsIn spec.attributes.semantics access.footprint.space=true)
    (hw : (MemoryOperation.mk (.gpuThread (geometry.threadId t)) .load spec.attributes (some access) none).wellFormed) :
    s.evalLoad geometry t memory oracle spec=.ok
      (({(s.emitMemory geometry t
        ⟨.gpuThread (geometry.threadId t),.load,spec.attributes,some access,none⟩).advance with
        query:=s.query+1}).write spec.dst value) := by
  simp only [MachineState.evalLoad]
  rw [hp]
  simp [MachineState.readOracle,MachineState.requireType,ho,ht,he,hs,hproxy,ha,hsem,hw,
    pure,Except.pure,bind,Except.bind,Except.mapError]

theorem store_known (s : MachineState) (t : ThreadCoord geometry) (spec : ScalarStore)
    (raw : BitVec 64) (value : Scalar) (encoded : EncodedScalar)
    (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer geometry t spec.address=.ok raw)
    (hv : s.operand geometry t spec.value=.ok value) (ht : spec.type.accepts value)
    (he : encodeMemoryValue spec.type value=some encoded) (hs : encoded.size≤8)
    (hproxy : spec.attributes.proxy=.generic) (hc : spec.space≠.constant) (hparam : spec.space≠.param)
    (ha : MachineState.makeMemoryAccess memory (geometry.threadId t) spec.space raw encoded=.ok access)
    (hwritable : ordinaryStoreWritable access.footprint.space=true)
    (hsem : ordinaryMemorySemanticsIn spec.attributes.semantics access.footprint.space=true)
    (hw : (MemoryOperation.mk (.gpuThread (geometry.threadId t)) .store spec.attributes none (some access)).wellFormed) :
    s.evalStore geometry t memory spec=.ok
      ((s.emitMemory geometry t
        ⟨.gpuThread (geometry.threadId t),.store,spec.attributes,none,some access⟩).advance) := by
  simp only [MachineState.evalStore]
  rw [hp,hv]
  simp [MachineState.requireType,ht,he,hs,hproxy,hc,hparam,ha,hwritable,hsem,hw,
    pure,Except.pure,bind,Except.bind]

theorem parameter_load_evaluates (s : MachineState) (t : ThreadCoord geometry) :
    s.evalLoad geometry t memory oracle parameterLoad=.ok (loaded s t .param 0) := by
  apply load_known s t parameterLoad 0 (.bits 64 0) (encodeInteger .w64 0)
    (zeroAccess t .param _ (by decide))
  · simp [MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,parameterLoad,
      pure,Except.pure,bind,Except.bind]
  · rfl
  · trivial
  · rfl
  · decide
  · rfl
  · exact zero_access t .param (Or.inl rfl) _ (by decide) 8 (by decide)
  · rfl
  · simp [MemoryOperation.wellFormed,parameterLoad,attrs,MemoryAttributes.wellFormed]

theorem global_load_evaluates (s : MachineState) (t : ThreadCoord geometry)
    (hpointer : s.registers 0=some (.bits 64 0)) :
    s.evalLoad geometry t memory oracle globalLoad=.ok (loaded s t .global 2) := by
  apply load_known s t globalLoad 0 (.bits 64 0) (encodeInteger .w64 0)
    (zeroAccess t .global _ (by decide))
  · simp [MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,globalLoad,hpointer,
      pure,Except.pure,bind,Except.bind]
  · rfl
  · trivial
  · rfl
  · decide
  · rfl
  · exact zero_access t .global (Or.inr rfl) _ (by decide) 8 (by decide)
  · rfl
  · simp [MemoryOperation.wellFormed,globalLoad,attrs,MemoryAttributes.wellFormed]

theorem global_store_evaluates (s : MachineState) (t : ThreadCoord geometry)
    (hpointer : s.registers 0=some (.bits 64 0))
    (hvalue : s.registers 3=some (.bits 32 1)) :
    s.evalStore geometry t memory globalStore=.ok (stored s t) := by
  apply store_known s t globalStore 0 (.bits 32 1) (encodeInteger .w32 1)
    (zeroAccess t .global _ (by decide))
  · simp [MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,globalStore,hpointer,
      pure,Except.pure,bind,Except.bind]
  · simp [MachineState.operand,globalStore,hvalue]
  · trivial
  · rfl
  · decide
  · rfl
  · decide
  · decide
  · exact zero_access t .global (Or.inr rfl) _ (by decide) 4 (by decide)
  · rfl
  · rfl
  · simp [MemoryOperation.wellFormed,globalStore,attrs,MemoryAttributes.wellFormed]

#print axioms parameter_load_evaluates
#print axioms global_load_evaluates
#print axioms global_store_evaluates


def states (cta : Fin 2) (index : Nat) : MachineState:=
  let t:=thread cta
  let s0:=MachineState.initial geometry t
  let s1:=loaded s0 t .param 0
  let s2:=s1.advance.write 1 (.bits 32 (BitVec.ofNat 32 cta.val))
  let s3:=s2.advance.write 4 (.predicate (decide (cta.val=0)))
  let s4:=if cta.val=0 then loaded s3 t .global 2 else s3.advance
  let s5:=s4.advance.write 3 (.bits 32 1)
  let s6:=if cta.val=0 then s5.advance else stored s5 t
  match index with
  | 0=>s0 | 1=>s1 | 2=>s2 | 3=>s3 | 4=>s4 | 5=>s5 | 6=>s6
  | _=>{s6.advance with
      status:=.exited
      events:=s6.events++[⟨.program ⟨geometry.threadId t,s6.instruction,0,0⟩,.threadExit⟩]}

set_option maxRecDepth 4096 in
theorem states_step (profile : MachineProfile) (cta : Fin 2) (index : Fin 7) :
    MachineState.tick program geometry (thread cta) profile memory oracle (states cta index.val)=
      states cta (index.val+1) := by
  fin_cases cta <;> fin_cases index
  all_goals first | solve | rfl
                  | skip
  all_goals simp [MachineState.tick,program,states,MachineState.step,MachineState.evalOpcode,
    MachineState.predicate,MachineState.initial,MachineState.advance,MachineState.write,
    MachineState.emitMemory,loaded,stored,PTX.put]
  all_goals first
    | solve | rw [parameter_load_evaluates];rfl
    | solve | rw [global_load_evaluates _ _ (by rfl)];rfl
    | solve | rw [global_store_evaluates _ _ (by rfl) (by rfl)];rfl

theorem actual_states (profile : MachineProfile) (cta : Fin 2) (index : Nat) (bound : index≤7) :
    MachineState.run program geometry (thread cta) profile memory oracle index=states cta index := by
  induction index with
  | zero=>rfl
  | succ index ih=>
      change MachineState.tick program geometry (thread cta) profile memory oracle
        (MachineState.run program geometry (thread cta) profile memory oracle index)=_
      rw [ih (by omega)]
      exact states_step profile cta ⟨index,by omega⟩

theorem complete (profile : MachineProfile) (cta : Fin 2) :
    ((execution profile).finalState (thread cta)).status=.exited := by
  change (MachineState.run program geometry (thread cta) profile memory oracle 7).status=.exited
  rw [actual_states profile cta 7 (by omega)]
  rfl

#print axioms states_step
#print axioms actual_states
#print axioms complete


theorem every_thread (t : ThreadCoord geometry) : ∃ cta : Fin 2,t=thread cta := by
  rcases t with ⟨⟨x,y,z⟩,⟨a,b,c⟩⟩
  fin_cases y;fin_cases z;fin_cases a;fin_cases b;fin_cases c
  exact ⟨x,rfl⟩

theorem execution_complete (profile : MachineProfile) : (execution profile).Complete := by
  intro t
  obtain ⟨cta,rfl⟩:=every_thread t
  exact complete profile cta

def rawEvents (cta : Fin 2) : List (Event SymbolicByte):=
  let t:=thread cta
  let id:=geometry.threadId t
  [⟨.program ⟨id,0,0,0⟩,.threadStart⟩,
   ⟨.program ⟨id,1,0,0⟩,.memory
      ⟨.gpuThread id,.load,attrs,some (zeroAccess t .param (encodeInteger .w64 0) (by decide)),none⟩⟩,
   if cta.val=0 then
     ⟨.program ⟨id,4,0,0⟩,.memory
      ⟨.gpuThread id,.load,attrs,some (zeroAccess t .global (encodeInteger .w64 0) (by decide)),none⟩⟩
   else
     ⟨.program ⟨id,6,0,0⟩,.memory
      ⟨.gpuThread id,.store,attrs,none,some (zeroAccess t .global (encodeInteger .w32 1) (by decide))⟩⟩,
   ⟨.program ⟨id,7,0,0⟩,.threadExit⟩]

theorem thread_coords : geometry.threadCoords=[thread 0,thread 1] := rfl

theorem actual_thread_events (profile : MachineProfile) (cta : Fin 2) :
    (execution profile).threadEvents (thread cta)=rawEvents cta := by
  change (MachineState.run program geometry (thread cta) profile memory oracle 7).events=_
  rw [actual_states profile cta 7 (by omega)]
  fin_cases cta <;> rfl

def site (i : Fin 8) : GlobalObservationSite:=
  ⟨⟨.global 0,BitVec.ofNat 64 i.val⟩,⟨1,i.val⟩⟩

def domain : GlobalObservationDomain memory.layout where
  sites:=(List.finRange 8).map site
  global:=by
    intro s hs
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨0,rfl⟩
  resolved:=by
    intro s hs
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hs
    have hm : i.val%18446744073709551616=i.val:=Nat.mod_eq_of_lt (by have h:=i.isLt;omega)
    simp [memory,layout,site,BitVec.toNat_ofNat,hm,i.isLt]
  unique:=by
    simp only [List.map_map]
    apply (List.nodup_finRange 8).map
    intro a b h
    apply Fin.ext
    exact congrArg PhysicalByte.offset h
  covers:=by
    intro device offset physical h
    cases device with
    | zero=>
      by_cases bound : offset.toNat<8
      · have he : physical=⟨1,offset.toNat⟩:=by
          simpa only [memory,layout,bound,↓reduceIte,Option.some.injEq] using h.symm
        subst physical
        apply List.mem_map.mpr
        refine ⟨site ⟨offset.toNat,bound⟩,List.mem_map.mpr ⟨⟨offset.toNat,bound⟩,List.mem_finRange _,rfl⟩,rfl⟩
      · simp [memory,layout,bound] at h
    | succ device=>simp [memory,layout] at h

def observed (profile : MachineProfile) : ObservedExecution (kernel profile):=
  ⟨execution profile,domain,fun _=>.bits 0⟩

def witness : ConsistencyWitness:=
  {rf:=fun _ _ _=>False
   co:=fun _ _ _=>False
   sc:=fun _ _=>False
   barriers:=⟨fun _=>0⟩
   mbarriers:=ExecutionGraph.emptyMBarrierMatching
   shuffles:=⟨fun _=>0⟩
   mma:=⟨fun _=>0⟩
   ldMatrix:=⟨fun _=>0⟩
   wgmma:=⟨fun _=>0⟩
   wgmmaControls:=⟨fun _=>0⟩}

noncomputable def graph (profile : MachineProfile) : ExecutionGraph SymbolicByte:=
  witness.graph (observed profile)

theorem actual_graph_events (profile : MachineProfile) :
    (graph profile).events=
      [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
      rawEvents 0++rawEvents 1++
      [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
      ((List.finRange 8).map (fun i=>observerEvent geometry.launch (site i) (.bits 0))) := by
  change [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
    geometry.threadCoords.flatMap (fun t : ThreadCoord geometry=>
      (MachineState.run program geometry t profile memory oracle 7).events)++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
    ((List.finRange 8).map (fun i=>observerEvent geometry.launch (site i) (.bits 0)))=_
  rw [thread_coords]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [actual_states profile 0 7 (by omega),actual_states profile 1 7 (by omega)]
  rfl

theorem initial_parameter_byte : initial ⟨0,0⟩=.bits 1 := rfl

#print axioms execution_complete
#print axioms actual_thread_events
#print axioms actual_graph_events

namespace RankRules
open ExecutionGraph
variable (g : ExecutionGraph SymbolicByte) (plain : ExecutionGraph.PlainEvents g) (rank : Nat → Nat)
include plain
theorem copy_order_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y)
    (completionForward : ∀ x y,g.completionSW x y → rank x<rank y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.copyAwareOrder barriers mbarriers x y) : rank x<rank y := by
  rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
  · exact completionForward x y (PlainEvents.ordinary_sw_completion g plain noRelease noSC barriers x y hordinary)
  · obtain ⟨write,read,hr,_⟩:=hrelease
    rcases hr with hr | hr
    · exact False.elim (PlainEvents.no_release_pattern g plain noRelease x write hr)
    · exact False.elim (PlainEvents.no_async_release g plain x write hr)
  · obtain ⟨object,ai,wi,ar,wr,wait,state,_,_,_,hr,_⟩:=hmbarrier
    rw [PlainEvents.no_mbarrier g plain] at hr
    cases hr
  · exact False.elim (PlainEvents.no_async_effect g plain x y hissue.1)
  · obtain ⟨issue,point,record,readOp,writeOp,hi,_⟩:=hcopy
    rw [PlainEvents.no_asyncIssue g plain] at hi
    cases hi
  · obtain ⟨issue,point,record,operation,_,_,hw,_⟩:=hgroup
    rw [PlainEvents.no_asyncWait g plain] at hw
    cases hw

theorem copy_base_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (poForward : ∀ x y,g.po x y → rank x<rank y)
    (completionForward : ∀ x y,g.completionSW x y → rank x<rank y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.copyAwareBaseCausality barriers mbarriers x y) : rank x<rank y := by
  induction h with
  | edge h =>
    rcases h with hpo | hcopy
    · exact poForward _ _ hpo
    · exact  copy_order_forward g plain rank noRelease noSC completionForward barriers mbarriers _ _ hcopy
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hpo | hcopy
    · exact poForward _ _ hpo
    · exact  copy_order_forward g plain rank noRelease noSC completionForward barriers mbarriers _ _ hcopy

theorem PlainEvents.no_wgmma_proxy_order (x y : Nat) : ¬g.wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,_,he,hkind,_⟩
  exact PlainEvents.no_proxy_kind g plain x event fence he hkind

theorem base_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (poForward : ∀ x y,g.po x y → rank x<rank y)
    (completionForward : ∀ x y,g.completionSW x y → rank x<rank y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.wgmmaAwareBaseCausality barriers mbarriers x y) : rank x<rank y := by
  induction h with
  | edge h =>
    rcases h with hcopy | hfence
    · exact  copy_base_forward g plain rank noRelease noSC poForward completionForward barriers mbarriers _ _ hcopy
    · exact False.elim (PlainEvents.no_wgmma_proxy_order g plain _ _ hfence)
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hcopy | hfence
    · exact  copy_base_forward g plain rank noRelease noSC poForward completionForward barriers mbarriers _ _ hcopy
    · exact False.elim (PlainEvents.no_wgmma_proxy_order g plain _ _ hfence)

theorem proxy_base_forward (base : Rel Nat)
    (baseForward : ∀ x y,base x y → rank x<rank y)
    (completionForward : ∀ x y,g.completionSW x y → rank x<rank y)
    (byte : PhysicalByte) (x y : Nat) (h : g.proxyPreservedBaseFor base byte x y) : rank x<rank y := by
  rcases h with (hb | hd) | hc
  · obtain ⟨ax,ay,px,py,_,_,_,_,hp⟩:=hb
    rcases hp with ⟨_,_,_,hb⟩ | ⟨_,_,_,hb⟩ | ⟨_,fence,hbridge,_⟩ |
      ⟨_,fence,hbridge,_⟩ | ⟨fence,last,hbridge,_⟩
    · exact baseForward x y hb
    · exact baseForward x y hb
    · obtain ⟨event,record,source,he,hkind,_⟩:=hbridge
      exact False.elim (PlainEvents.no_proxy_kind g plain fence event record he hkind)
    · obtain ⟨event,record,destination,he,hkind,_⟩:=hbridge
      exact False.elim (PlainEvents.no_proxy_kind g plain fence event record he hkind)
    · obtain ⟨event,record,source,he,hkind,_⟩:=hbridge
      exact False.elim (PlainEvents.no_proxy_kind g plain fence event record he hkind)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,hf,_⟩:=hd
    obtain ⟨rp,ap,rFence,aFence,hr,_⟩:=hf
    rw [PlainEvents.no_proxyFence g plain] at hr
    cases hr
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,hbefore,hcomp,hafter⟩:=hc
    have hleft : rank x≤rank first := by
      rcases hbefore with h | h
      · exact Nat.le_of_eq (congrArg rank h)
      · exact Nat.le_of_lt (baseForward x first h)
    have hright : rank finish≤rank y := by
      rcases hafter with h | h
      · exact Nat.le_of_eq (congrArg rank h)
      · exact Nat.le_of_lt (baseForward finish y h)
    have hmiddle:=completionForward first finish hcomp
    omega

omit plain in
theorem observation_forward_of_rf_forward (rfForward : ∀ byte x y,g.rf byte (.event x) y → rank x<rank y)
    (x y : Nat) (h : g.toByteGraph.Observation g.po x y) : rank x<rank y := by
  induction h with
  | direct _ hrf => obtain ⟨byte,hrf⟩:=hrf;exact rfForward byte _ _ hrf
  | throughRMW _ _ _ ihfirst ihlast => exact Nat.lt_trans ihfirst ihlast

theorem cause_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (poForward : ∀ x y,g.po x y → rank x<rank y)
    (completionForward : ∀ x y,g.completionSW x y → rank x<rank y)
    (rfForward : ∀ byte x y,g.rf byte (.event x) y → rank x<rank y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) (h : g.wgmmaAwareCause barriers mbarriers byte x y) : rank x<rank y := by
  have hb:=(g.wgmmaAwareCause_iff_without_completions barriers mbarriers
    (PlainEvents.no_mbarrier g plain) (PlainEvents.no_asyncWait g plain) byte x y).mp h
  have hf:= base_forward g plain rank noRelease noSC poForward completionForward barriers mbarriers
  rcases hb with hp | ⟨middle,ho,hp⟩
  · exact  proxy_base_forward g plain rank _ hf completionForward byte x y hp
  · exact Nat.lt_trans (observation_forward_of_rf_forward g rank rfForward x middle ho)
      ( proxy_base_forward g plain rank _ hf completionForward byte middle y hp)


#print axioms cause_forward
end RankRules


theorem graph_plain (profile : MachineProfile) : ExecutionGraph.PlainEvents (graph profile) := by
  intro id event he
  have all : ∀ e∈(graph profile).events,PlainEvent e := by
    rw [actual_graph_events]
    simp [rawEvents,PlainEvent,observerEvent]
  exact all event (List.mem_of_getElem? he)

theorem graph_ownership (profile : MachineProfile) : (graph profile).eventOwnership := by
  intro id event he
  have all : ∀ e∈(graph profile).events,e.ownershipOK := by
    rw [actual_graph_events]
    simp [rawEvents,Event.ownershipOK,Event.memory?,EventOrigin.participant,observerEvent]
  exact all event (List.mem_of_getElem? he)

theorem graph_points (profile : MachineProfile) : (graph profile).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  rw [actual_graph_events]
  decide

theorem graph_no_release (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : event.hasRelease=false := by
  have all : ∀ e∈(graph profile).events,e.hasRelease=false := by
    rw [actual_graph_events]
    simp [rawEvents,Event.hasRelease,observerEvent,Event.memory?,attrs]
  exact all event (List.mem_of_getElem? he)

theorem graph_length (profile : MachineProfile) : (graph profile).events.length=18 := by
  rw [actual_graph_events]
  rfl

theorem graph_index_bound (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : id<18 := by
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp he
  rw [graph_length] at bound
  exact bound

theorem point_index_bound (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (hp : (graph profile).programPoint id=some point) : id<18 := by
  cases he : (graph profile).event? id with
  | none=>simp [ExecutionGraph.programPoint,he] at hp
  | some event=>exact graph_index_bound profile id event he

def swapThreadRank (id : Nat) : Nat :=
  if 1 ≤ id ∧ id ≤ 4 then id+4 else if 5 ≤ id ∧ id ≤ 8 then id-4 else id

set_option maxHeartbeats 2000000 in
theorem po_swap_rank_finite (profile : MachineProfile) :
    ∀ x y : Fin 18,(graph profile).po x.val y.val →
      x.val<y.val ∧ swapThreadRank x.val<swapThreadRank y.val := by
  intro x y
  fin_cases x <;> fin_cases y
  all_goals first
    | exact fun _=>by decide
    | intro h
      simp [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
        actual_graph_events,rawEvents,site,observerEvent,Event.programPoint,
        EventOrigin.programPoint,ProgramPoint.before,geometry,thread,
        LaunchGeometry.threadId,LaunchGeometry.clusterRank,Coord3.linear] at h

theorem po_swap_rank (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).po x y) : swapThreadRank x<swapThreadRank y := by
  obtain ⟨p,q,hp,hq,hbefore⟩:=h
  exact (po_swap_rank_finite profile ⟨x,point_index_bound profile x p hp⟩
    ⟨y,point_index_bound profile y q hq⟩ ⟨p,q,hp,hq,hbefore⟩).2

#print axioms graph_plain
#print axioms graph_points
#print axioms po_swap_rank


theorem po_forward (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).po x y) : x<y := by
  obtain ⟨p,q,hp,hq,hbefore⟩:=h
  exact (po_swap_rank_finite profile ⟨x,point_index_bound profile x p hp⟩
    ⟨y,point_index_bound profile y q hq⟩ ⟨p,q,hp,hq,hbefore⟩).1

theorem completion_index_bounds (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).completionSW x y) : x<18 ∧ y<18 := by
  rcases h with ⟨a,b,p,l,ha,hb,_⟩ | ⟨a,b,l,addr,ha,hb,_⟩ |
    ⟨a,b,p,l,ha,hb,_⟩ | ⟨a,b,t,instruction,agent,slot,l,ha,hb,_⟩
  all_goals exact ⟨graph_index_bound profile x _ ha,graph_index_bound profile y _ hb⟩

set_option maxHeartbeats 2000000 in
theorem completion_order_bounds_finite (profile : MachineProfile) :
    ∀ x y : Fin 18,(graph profile).completionSW x.val y.val →
      x.val<y.val ∧ swapThreadRank x.val<swapThreadRank y.val := by
  intro x y
  fin_cases x <;> fin_cases y
  all_goals first
    | exact fun _=>by decide
    | intro h
      simp [ExecutionGraph.completionSW,ExecutionGraph.event?,
        actual_graph_events,rawEvents,site,observerEvent,Event.memory?,
        geometry,thread,LaunchGeometry.threadId,LaunchGeometry.clusterRank,
        Coord3.linear,ThreadId.launch] at h

theorem completion_order_bounds (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).completionSW x y) :
    x<y ∧ swapThreadRank x<swapThreadRank y := by
  have bounds:=completion_index_bounds profile x y h
  exact completion_order_bounds_finite profile ⟨x,bounds.1⟩ ⟨y,bounds.2⟩ h

#print axioms po_forward
#print axioms completion_order_bounds

#print axioms zero_access
end PTX.Model.Tests.ParameterExecutionDraft
