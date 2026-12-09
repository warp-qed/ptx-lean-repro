import Common.PTX.MemoryModel.ComponentConsistency
import Common.Proof.Relations.CausalityAbsenceRules
namespace PTX.Model

def PlainEvent (event : Event SymbolicByte) : Prop :=
  (match event.origin with | .asynchronous _ _ _ _=>False | _=>True) ∧
  (match event.kind with
    | .memory _ | .threadStart | .threadExit | .boundary _=>True
    | _=>False)

namespace ExecutionGraph

def PlainEvents (g : ExecutionGraph SymbolicByte) : Prop :=
  ∀ id event,g.event? id=some event → PlainEvent event

variable (g : ExecutionGraph SymbolicByte) (plain : g.PlainEvents)
include plain

theorem PlainEvents.no_asyncIssue (id : Nat) : g.asyncIssue? id=none := by
  cases he : g.event? id with
  | none => simp [asyncIssue?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,asyncIssue?]

theorem PlainEvents.no_asyncWait (id : Nat) : g.asyncWait? id=none := by
  cases he : g.event? id with
  | none => simp [asyncWait?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,asyncWait?]

theorem PlainEvents.no_mbarrier (id : Nat) : g.mbarrier? id=none := by
  cases he : g.event? id with
  | none => simp [mbarrier?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,mbarrier?]

theorem PlainEvents.no_shuffle (id : Nat) : g.shuffle? id=none := by
  cases he : g.event? id with
  | none => simp [shuffle?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,shuffle?,Event.shuffle?]

theorem PlainEvents.no_mma16816 (id : Nat) : g.mma16816? id=none := by
  cases he : g.event? id with
  | none => simp [mma16816?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,mma16816?]

theorem PlainEvents.no_ldMatrix (id : Nat) : g.ldMatrix? id=none := by
  cases he : g.event? id with
  | none => simp [ldMatrix?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,ldMatrix?]

theorem PlainEvents.no_wgmmaIssue (id : Nat) : g.wgmmaIssue? id=none := by
  cases he : g.event? id with
  | none => simp [wgmmaIssue?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,wgmmaIssue?]

theorem PlainEvents.no_wgmmaControl (id : Nat) : g.wgmmaControl? id=none := by
  cases he : g.event? id with
  | none => simp [wgmmaControl?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,wgmmaControl?]

theorem PlainEvents.no_proxyFence (id : Nat) : g.proxyFence? id=none := by
  cases he : g.event? id with
  | none => simp [proxyFence?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,proxyFence?]

theorem PlainEvents.no_barrierArrival (id : Nat) : g.barrierArrival? id=none := by
  cases he : g.event? id with
  | none => simp [barrierArrival?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,barrierArrival?,Event.barrierArrival?]

theorem PlainEvents.no_barrierReturn (id : Nat) : g.barrierReturn? id=none := by
  cases he : g.event? id with
  | none => simp [barrierReturn?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,barrierReturn?,Event.barrierReturn?]

theorem PlainEvents.no_placementRead (id : Nat) : g.placementRead? id=none := by
  cases he : g.event? id with
  | none => simp [placementRead?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [PlainEvent,placementRead?]


theorem PlainEvents.no_asynchronous (id : Nat) (event : Event SymbolicByte)
    (thread : ThreadId) (instruction agent slot : Nat) (he : g.event? id=some event) :
    event.origin≠.asynchronous thread instruction agent slot := by
  intro h
  have hp:=plain id event he
  simp [PlainEvent,h] at hp

theorem PlainEvents.no_mbarrier_kind (id : Nat) (event : Event SymbolicByte)
    (record : MBarrierRecord) (he : g.event? id=some event) : event.kind≠.mbarrier record := by
  intro h
  have hp:=plain id event he
  simp [PlainEvent,h] at hp

theorem PlainEvents.no_proxy_kind (id : Nat) (event : Event SymbolicByte)
    (fence : ProxyFence) (he : g.event? id=some event) : event.kind≠.proxyFence fence := by
  intro h
  have hp:=plain id event he
  simp [PlainEvent,h] at hp

theorem PlainEvents.async_origins_unique : g.uniqueAsyncOrigins := by
  intro x y first last thread instruction agent slot hx _ ho _
  exact False.elim (PlainEvents.no_asynchronous g plain x first thread instruction agent slot hx ho)

theorem PlainEvents.async_identities : g.AsyncIdentityRules := by
  constructor
  · intros
    simp_all [PlainEvents.no_asyncIssue g plain]
  · intros
    simp_all [PlainEvents.no_asyncIssue g plain]
  · intro id event identity he hid
    have hp:=plain id event he
    cases ho : event.origin <;> simp_all [PlainEvent,EventOrigin.asyncIdentity?]

def emptyMBarrierMatching : MBarrierMatching :=
  ⟨fun _=>[],fun _ _=>MBarrierLife.initial,fun _=>0⟩

theorem PlainEvents.barriers (geometry : LaunchGeometry) (matching : BarrierMatching) :
    g.FullCTABarrierRules geometry matching := by
  constructor <;> intros <;> simp_all [ExecutionGraph.PairedBarrierReturns,PlainEvents.no_barrierArrival g plain,PlainEvents.no_barrierReturn g plain]

theorem PlainEvents.mbarriers : g.MBarrierProtocol emptyMBarrierMatching := by
  constructor
  · intro object;simp [emptyMBarrierMatching]
  · intro id record hm
    rw [PlainEvents.no_mbarrier g plain] at hm
    cases hm
  · intros;simp_all [mbarrierPosition,emptyMBarrierMatching]
  · intro object;rfl
  · intros;simp_all [mbarrierPosition,emptyMBarrierMatching]
  · intros;simp_all [mbarrierPosition,emptyMBarrierMatching]
  · intros;simp_all [mbarrierPosition,emptyMBarrierMatching]
  · intros;simp_all [mbarrierPosition,emptyMBarrierMatching]

omit plain in
theorem empty_mbarrier_serialization (base : Rel Nat) :
    mbarrierCausalityCompatible emptyMBarrierMatching base := by
  simp [mbarrierCausalityCompatible,mbarrierPosition,emptyMBarrierMatching]

theorem PlainEvents.shuffles (geometry : LaunchGeometry) (matching : ShuffleMatching) :
    g.ShuffleRules geometry matching := by
  constructor <;> intros <;> simp_all [PlainEvents.no_shuffle g plain]

theorem PlainEvents.mma (geometry : LaunchGeometry) (matching : Mma16816Matching) :
    g.Mma16816Protocol geometry matching := by
  constructor <;> intros <;> simp_all [PlainEvents.no_mma16816 g plain]

theorem PlainEvents.ldMatrix (geometry : LaunchGeometry) (matching : LdMatrixMatching) :
    g.LdMatrixProtocol geometry matching := by
  constructor <;> intros <;> simp_all [PlainEvents.no_ldMatrix g plain]

theorem PlainEvents.wgmma {kernel : KernelLaunch} (execution : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    g.WgmmaProtocol execution matching controls cause := by
  constructor
  · constructor <;> intros <;> simp_all [PlainEvents.no_wgmmaIssue g plain]
  · constructor <;> intros <;> simp_all [PlainEvents.no_wgmmaControl g plain]
  · simp [WgmmaResultRule,PlainEvents.no_wgmmaIssue g plain]

theorem PlainEvents.no_complete_tx (issue complete : Nat) : ¬g.bulkCompleteTxOf issue complete := by
  rintro ⟨point,record,address,bytes,control,_,_,_,hm,_⟩
  rw [PlainEvents.no_mbarrier g plain] at hm
  cases hm

theorem PlainEvents.bulk_completion : g.BulkCompletionProtocol := by
  constructor
  · intros;simp_all [PlainEvents.no_asyncIssue g plain]
  · intro issue a b ha _
    exact False.elim (PlainEvents.no_complete_tx g plain issue a ha)
  · intro id event record count he _ hkind _
    exact False.elim (PlainEvents.no_mbarrier_kind g plain id event record he hkind)

theorem PlainEvents.no_copy_arrival (issue arrival : Nat) : ¬g.copyMBarrierArrivalOf issue arrival := by
  rintro ⟨_,_,_,_,control,_,_,_,hm,_⟩
  rw [PlainEvents.no_mbarrier g plain] at hm
  cases hm

theorem PlainEvents.no_copy_reserve (issue reserve : Nat) : ¬g.copyMBarrierReserveOf issue reserve := by
  rintro ⟨_,_,_,event,_,control,_,_,he,_,_,_,hk,_⟩
  exact PlainEvents.no_mbarrier_kind g plain reserve event control he hk

theorem PlainEvents.copy_mbarrier_completion : g.CopyMBarrierProtocol emptyMBarrierMatching := by
  constructor
  · intros;simp_all [PlainEvents.no_asyncIssue g plain]
  · intro issue a b ha _
    exact False.elim (PlainEvents.no_copy_arrival g plain issue a ha)
  · intros;simp_all [PlainEvents.no_asyncIssue g plain]
  · intro issue a b ha _
    exact False.elim (PlainEvents.no_copy_reserve g plain issue a ha)
  · intro issue reserve arrival _ ha
    exact False.elim (PlainEvents.no_copy_arrival g plain issue arrival ha)
  · intro id event control count drop tx noComplete token he _ hkind _
    exact False.elim (PlainEvents.no_mbarrier_kind g plain id event control he hkind)
  · intro id control count hm _
    rw [PlainEvents.no_mbarrier g plain] at hm
    cases hm


theorem PlainEvents.no_release_fence (id : Nat) (event : Event SymbolicByte)
    (he : g.event? id=some event) : ¬event.releaseFence := by
  rintro ⟨sem,scope,hkind,_⟩
  have hp:=plain id event he
  simp [PlainEvent,hkind] at hp

theorem PlainEvents.no_release_pattern
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (first write : Nat) : ¬g.ordinaryReleasePattern first write := by
  rintro (⟨_,_,event,he,hr⟩ | ⟨_,_,(⟨event,he,hf⟩ | ⟨_,event,_,_,he,_,_,hr⟩)⟩)
  · rw [noRelease first event he] at hr
    cases hr
  · exact PlainEvents.no_release_fence g plain first event he hf
  · rw [noRelease first event he] at hr
    cases hr

theorem PlainEvents.no_async_effect (issue effect : Nat) : ¬g.asyncEffectOf issue effect := by
  rintro ⟨point,record,event,hi,_⟩
  rw [PlainEvents.no_asyncIssue g plain] at hi
  cases hi

theorem PlainEvents.no_async_release (first write : Nat) : ¬g.asyncReleasePattern first write := by
  rintro ⟨issue,event,he,_⟩
  exact PlainEvents.no_async_effect g plain issue write he

theorem PlainEvents.ordinary_sw_completion
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (barriers : BarrierMatching) (x y : Nat)
    (h : g.ordinarySW barriers x y) : g.completionSW x y := by
  rcases h with hsc | hbarrier | hrelease | hcompletion
  · exact False.elim (noSC x y hsc)
  · obtain ⟨a,b,p,q,ua,ub,hx,hy,ho,hbo,hk,_⟩:=hbarrier
    have hp:=plain x a hx
    simp [PlainEvent,hk] at hp
  · obtain ⟨write,read,hr,_⟩:=hrelease
    exact False.elim (PlainEvents.no_release_pattern g plain noRelease x write hr)
  · exact hcompletion

theorem PlainEvents.copy_order_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.copyAwareOrder barriers mbarriers x y) : x<y := by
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

theorem PlainEvents.copy_base_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (poForward : ∀ x y,g.po x y → x<y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.copyAwareBaseCausality barriers mbarriers x y) : x<y := by
  induction h with
  | edge h =>
    rcases h with hpo | hcopy
    · exact poForward _ _ hpo
    · exact PlainEvents.copy_order_forward g plain noRelease noSC completionForward barriers mbarriers _ _ hcopy
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hpo | hcopy
    · exact poForward _ _ hpo
    · exact PlainEvents.copy_order_forward g plain noRelease noSC completionForward barriers mbarriers _ _ hcopy

theorem PlainEvents.no_wgmma_proxy_order (x y : Nat) : ¬g.wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,_,he,hkind,_⟩
  exact PlainEvents.no_proxy_kind g plain x event fence he hkind

theorem PlainEvents.base_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (poForward : ∀ x y,g.po x y → x<y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.wgmmaAwareBaseCausality barriers mbarriers x y) : x<y := by
  induction h with
  | edge h =>
    rcases h with hcopy | hfence
    · exact PlainEvents.copy_base_forward g plain noRelease noSC poForward completionForward barriers mbarriers _ _ hcopy
    · exact False.elim (PlainEvents.no_wgmma_proxy_order g plain _ _ hfence)
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hcopy | hfence
    · exact PlainEvents.copy_base_forward g plain noRelease noSC poForward completionForward barriers mbarriers _ _ hcopy
    · exact False.elim (PlainEvents.no_wgmma_proxy_order g plain _ _ hfence)

theorem PlainEvents.proxy_base_forward (base : Rel Nat)
    (baseForward : ∀ x y,base x y → x<y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (byte : PhysicalByte) (x y : Nat) (h : g.proxyPreservedBaseFor base byte x y) : x<y := by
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
    have hleft : x≤first := by
      rcases hbefore with h | h
      · omega
      · exact Nat.le_of_lt (baseForward x first h)
    have hright : finish≤y := by
      rcases hafter with h | h
      · omega
      · exact Nat.le_of_lt (baseForward finish y h)
    have hmiddle:=completionForward first finish hcomp
    omega

omit plain in
theorem observation_forward_of_rf_forward (rfForward : ∀ byte x y,g.rf byte (.event x) y → x<y)
    (x y : Nat) (h : g.toByteGraph.Observation g.po x y) : x<y := by
  induction h with
  | direct _ hrf => obtain ⟨byte,hrf⟩:=hrf;exact rfForward byte _ _ hrf
  | throughRMW _ _ _ ihfirst ihlast => exact Nat.lt_trans ihfirst ihlast

theorem PlainEvents.cause_forward
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y) (poForward : ∀ x y,g.po x y → x<y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (rfForward : ∀ byte x y,g.rf byte (.event x) y → x<y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) (h : g.wgmmaAwareCause barriers mbarriers byte x y) : x<y := by
  have hb:=(g.wgmmaAwareCause_iff_without_completions barriers mbarriers
    (PlainEvents.no_mbarrier g plain) (PlainEvents.no_asyncWait g plain) byte x y).mp h
  have hf:=PlainEvents.base_forward g plain noRelease noSC poForward completionForward barriers mbarriers
  rcases hb with hp | ⟨middle,ho,hp⟩
  · exact PlainEvents.proxy_base_forward g plain _ hf completionForward byte x y hp
  · exact Nat.lt_trans (observation_forward_of_rf_forward g rfForward x middle ho)
      (PlainEvents.proxy_base_forward g plain _ hf completionForward byte middle y hp)

#print axioms PlainEvents.copy_mbarrier_completion
#print axioms PlainEvents.cause_forward
end ExecutionGraph
end PTX.Model
