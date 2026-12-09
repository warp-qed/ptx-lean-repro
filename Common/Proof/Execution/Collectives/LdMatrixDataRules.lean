import Common.PTX.Semantics.LdMatrixMachine
import Common.PTX.MemoryModel.Protocols.LdMatrixProtocol
import Common.Proof.Values.FiniteRules
import Common.Proof.Execution.State.MatrixRegisterRules
import Common.Proof.Execution.Memory.MemoryAccessRules
namespace PTX.Model.MachineState
private theorem ldData_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

private theorem ldData_bind_success {α β : Type} (value : Except MachineFault α)
    (action : α → Except MachineFault β) (result : β) (h : (value >>= action)=.ok result) :
    ∃ input,value=.ok input ∧ action input=.ok result := by
  cases value with
  | error fault=>cases h
  | ok input=>exact ⟨input,rfl,h⟩

theorem evalLdMatrix_all_lane_address_check (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction)
    (h : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    checkLdMatrixAllLaneAddress s geometry thread environment spec=.ok () := by
  unfold evalLdMatrix at h
  obtain ⟨value,checked,_⟩:=ldData_bind_success _ _ _ h
  cases value
  exact checked

/-- On the all-lane target, every successful instruction supplies a real,
allocated shared address even when that lane contributes no matrix row.
This is an evaluator consequence, not an extra Kernel Pre assumption. -/
theorem evalLdMatrix_all_lane_address_provenance (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : LdMatrixInstruction)
    (allLanes : spec.checkAllLaneAddresses=true)
    (success : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    ∃ raw address, s.memoryPointer geometry thread spec.address=.ok raw ∧
      environment.addressing.resolve (geometry.threadId thread) spec.space raw=some address ∧
      address.space=.shared (geometry.threadId thread).cta ∧
      (environment.layout address).isSome=true := by
  have checked:=evalLdMatrix_all_lane_address_check s next geometry thread environment oracle spec success
  simp only [checkLdMatrixAllLaneAddress,allLanes,ite_true] at checked
  obtain ⟨raw,hraw,checked⟩:=ldData_bind_success _ _ _ checked
  cases resolved : environment.addressing.resolve (geometry.threadId thread) spec.space raw with
  | none=>simp [resolved,bind,Except.bind,ldData_throw] at checked
  | some address=>
    simp only [resolved,pure,Except.pure,bind,Except.bind] at checked
    by_cases owned : address.space=.shared (geometry.threadId thread).cta
    · simp only [owned,bne_self_eq_false,Bool.false_eq_true,ite_false] at checked
      cases allocated : environment.layout address with
      | none=>simp [allocated,ldData_throw] at checked
      | some physical=>exact ⟨raw,address,hraw,resolved,owned,by rw [allocated];rfl⟩
    · have bad : (address.space != .shared (geometry.threadId thread).cta)=true := by
        simpa only [bne_iff_ne] using owned
      simp [bad,ldData_throw] at checked

#print axioms evalLdMatrix_all_lane_address_check
#print axioms evalLdMatrix_all_lane_address_provenance

theorem evalLdMatrix_header_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction)
    (h : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    ∃ (raw : BitVec 64) (address : Option ByteAddress),
      spec.format.isHalf=true ∧ (spec.space=.generic ∨ spec.space=.sharedCTA) ∧
      ((List.finRange spec.count.registers).map spec.destination).Nodup ∧
      s.memoryPointer geometry thread spec.address=.ok raw ∧
      environment.addressing.resolve (geometry.threadId thread) spec.space raw=address ∧
      ((geometry.threadId thread).lane.val<8*spec.count.registers →
        ∃ row,address=some row ∧ row.space=.shared (geometry.threadId thread).cta ∧
          raw.toNat%16=0 ∧ row.offset.toNat%16=0) := by
  classical
  have checked:=evalLdMatrix_all_lane_address_check s next geometry thread environment oracle spec h
  unfold evalLdMatrix at h
  rw [checked] at h
  simp only [bind,Except.bind] at h
  cases hf : spec.format.isHalf with
  | false=>simp [evalLdMatrix,hf,bind,Except.bind] at h
  | true=>
    by_cases hs : spec.space=.generic ∨ spec.space=.sharedCTA
    · have hbadspace : (spec.space != .generic && spec.space != .sharedCTA)=false := by
        rcases hs with hs | hs <;> rw [hs] <;> rfl
      by_cases hd : ((List.finRange spec.count.registers).map spec.destination).Nodup
      · simp only [evalLdMatrix,hf,Bool.not_true,Bool.false_eq_true,ite_false,hbadspace,hd,not_true_eq_false] at h
        obtain ⟨raw,hraw,h⟩:=ldData_bind_success _ _ _ h
        by_cases supplier : (geometry.threadId thread).lane.val<8*spec.count.registers
        · simp only [supplier,ite_true] at h
          cases hr : environment.addressing.resolve (geometry.threadId thread) spec.space raw with
          | none=>simp [hr,bind,Except.bind,ldData_throw] at h
          | some row=>
            simp only [hr,pure,Except.pure,bind,Except.bind] at h
            by_cases owner : row.space=.shared (geometry.threadId thread).cta
            · simp only [owner,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
              by_cases aligned : raw.toNat%16=0 ∧ row.offset.toNat%16=0
              · exact ⟨raw,some row,rfl,hs,hd,hraw,hr,fun _=>⟨row,rfl,owner,aligned⟩⟩
              · have bad : (raw.toNat%16 != 0 || row.offset.toNat%16 != 0)=true := by
                  simp only [Bool.or_eq_true,bne_iff_ne]
                  exact not_and_or.mp aligned
                simp [bad,ldData_throw] at h
            · have bad : (row.space != .shared (geometry.threadId thread).cta)=true := by
                simpa only [bne_iff_ne] using owner
              simp [bad,ldData_throw] at h
        · exact ⟨raw,environment.addressing.resolve (geometry.threadId thread) spec.space raw,
            rfl,hs,hd,hraw,rfl,fun hh=>False.elim (supplier hh)⟩
      · simp [evalLdMatrix,hf,hbadspace,hd,bind,Except.bind] at h
    · have hbadspace : (spec.space != .generic && spec.space != .sharedCTA)=true := by
        simp only [Bool.and_eq_true,bne_iff_ne]
        exact ⟨fun he=>hs (Or.inl he),fun he=>hs (Or.inr he)⟩
      simp [evalLdMatrix,hf,hbadspace,bind,Except.bind] at h

#print axioms evalLdMatrix_header_provenance
end PTX.Model.MachineState


namespace PTX.Model.MachineState

structure LdMatrixData (spec : LdMatrixInstruction) where
  raw : BitVec 64
  address : Option ByteAddress
  order : EventOrder (2*spec.count.registers)
  values : Fin spec.count.registers → Fin 2 → ℝ
  accesses : Fin (2*spec.count.registers) → MemoryAccess SymbolicByte

def LdMatrixData.record {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) : LdMatrixRecord :=
  {pc:=s.pc,count:=spec.count,transpose:=spec.transpose,format:=spec.format,address:=d.address
   source:=fun i=>⟨(d.accesses i).footprint.space,(d.accesses i).footprint.base⟩
   values:=d.values}

def LdMatrixData.next {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : MachineState :=
  let issuer:=geometry.threadId thread
  let control : Event SymbolicByte:=⟨.program ⟨issuer,s.instruction,0,0⟩,.ldMatrix (d.record s)⟩
  let reads : List (Event SymbolicByte):=
    (List.finRange (2*spec.count.registers)).map (fun i=>
      ⟨.program ⟨issuer,s.instruction,i.val+1,(d.order.rank i).val+1⟩,
       .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.generic⟩,some (d.accesses i),none⟩⟩)
  let next : MachineState:={s with query:=s.query+1+3*spec.count.registers,events:=s.events++[control]++reads}
  (next.writeRegisters spec.count.registers spec.destination (fun i=>.packedReal spec.format 2 (d.values i))).advance

noncomputable def ldMatrixDataAccess (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (values : Fin spec.count.registers → Fin 2 → ℝ)
    (i : Fin (2*spec.count.registers)) : Except MachineFault (MemoryAccess SymbolicByte) := do
  let issuer:=geometry.threadId thread
  let matrix : Fin spec.count.registers:=⟨i.val/2,by omega⟩
  let half : Fin 2:=⟨i.val%2,by omega⟩
  let selection:=ldMatrixSelection spec.count spec.transpose issuer.lane matrix half
  let baseValue ← readOracle oracle (s.query+1+spec.count.registers+i.val)
  let base ← (pointerBits baseValue).mapError (fun _=>MachineFault.oracleType)
  let pointer:=base+BitVec.ofNat 64 (2*selection.column.val)
  let payload : EncodedScalar:=⟨spec.format.bytes,spec.format.bytes_positive,realBytes spec.format (values matrix half)⟩
  let access ← makeMemoryAccess environment issuer spec.space pointer payload
  if access.footprint.space != .shared issuer.cta then
    throw (.memory "ldmatrix data must belong to the executing CTA")
  return access

noncomputable def ldMatrixDataTail (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (raw : BitVec 64) (address : Option ByteAddress) : Except MachineFault MachineState := do
  let order ← readEventOrder oracle s.query (2*spec.count.registers)
  let values ← traverseFin spec.count.registers (fun i=>do
    let value ← readOracle oracle (s.query+1+i.val)
    (packedHalf spec.format 2 value).mapError (fun _=>MachineFault.oracleType))
  let accesses ← traverseFin (2*spec.count.registers) (ldMatrixDataAccess s geometry thread environment oracle spec values)
  return (LdMatrixData.mk raw address order values accesses).next s geometry thread

theorem evalLdMatrix_eq_data_tail (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (raw : BitVec 64) (address : Option ByteAddress)
    (hf : spec.format.isHalf=true) (hs : spec.space=.generic ∨ spec.space=.sharedCTA)
    (hd : ((List.finRange spec.count.registers).map spec.destination).Nodup)
    (hraw : s.memoryPointer geometry thread spec.address=.ok raw)
    (hr : environment.addressing.resolve (geometry.threadId thread) spec.space raw=address)
    (provided : (geometry.threadId thread).lane.val<8*spec.count.registers →
      ∃ row,address=some row ∧ row.space=.shared (geometry.threadId thread).cta ∧
        raw.toNat%16=0 ∧ row.offset.toNat%16=0)
    (checked : checkLdMatrixAllLaneAddress s geometry thread environment spec=.ok ()) :
    s.evalLdMatrix geometry thread environment oracle spec=
      ldMatrixDataTail s geometry thread environment oracle spec raw address := by
  classical
  have hbadspace : (spec.space != .generic && spec.space != .sharedCTA)=false := by
    rcases hs with hs | hs <;> rw [hs] <;> rfl
  simp only [evalLdMatrix,checked,hf,Bool.not_true,Bool.false_eq_true,ite_false,hbadspace,hd,not_true_eq_false,
    hraw,hr,pure,Except.pure,bind,Except.bind]
  by_cases supplier : (geometry.threadId thread).lane.val<8*spec.count.registers
  · obtain ⟨row,hrow,owner,rawAlign,addressAlign⟩:=provided supplier
    simp only [supplier,ite_true,hrow,owner,rawAlign,addressAlign,bne_self_eq_false,Bool.false_or,
      Bool.false_eq_true,ite_false]
    rfl
  · simp only [supplier,ite_false]
    rfl

#print axioms evalLdMatrix_eq_data_tail
end PTX.Model.MachineState


namespace PTX.Model.MachineState

structure LdMatrixData.Valid {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) : Prop where
  format : spec.format.isHalf=true
  space : spec.space=.generic ∨ spec.space=.sharedCTA
  destinations : ((List.finRange spec.count.registers).map spec.destination).Nodup
  rawPointer : s.memoryPointer geometry thread spec.address=.ok d.raw
  addressResolved : environment.addressing.resolve (geometry.threadId thread) spec.space d.raw=d.address
  providedRow : (geometry.threadId thread).lane.val<8*spec.count.registers →
    ∃ row,d.address=some row ∧ row.space=.shared (geometry.threadId thread).cta ∧
      d.raw.toNat%16=0 ∧ row.offset.toNat%16=0
  queryOrder : readEventOrder oracle s.query (2*spec.count.registers)=.ok d.order
  values : ∀ i : Fin spec.count.registers,(readOracle oracle (s.query+1+i.val) >>=
    fun value=>(packedHalf spec.format 2 value).mapError (fun _=>MachineFault.oracleType))=.ok (d.values i)
  accesses : ∀ i : Fin (2*spec.count.registers),
    ldMatrixDataAccess s geometry thread environment oracle spec d.values i=.ok (d.accesses i)
  nextState : next=d.next s geometry thread
  allLaneAddress : checkLdMatrixAllLaneAddress s geometry thread environment spec=.ok ()

theorem evalLdMatrix_data_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (h : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    ∃ d : LdMatrixData spec,d.Valid s next geometry thread environment oracle := by
  have checked:=evalLdMatrix_all_lane_address_check s next geometry thread environment oracle spec h
  obtain ⟨raw,address,hf,hs,hd,hraw,hr,provided⟩:=
    evalLdMatrix_header_provenance s next geometry thread environment oracle spec h
  rw [evalLdMatrix_eq_data_tail s geometry thread environment oracle spec raw address hf hs hd hraw hr provided checked] at h
  unfold ldMatrixDataTail at h
  obtain ⟨order,ho,h⟩:=ldData_bind_success _ _ _ h
  obtain ⟨values,hv,h⟩:=ldData_bind_success _ _ _ h
  obtain ⟨accesses,ha,h⟩:=ldData_bind_success _ _ _ h
  simp only [pure,Except.pure,Except.ok.injEq] at h
  refine ⟨⟨raw,address,order,values,accesses⟩,?_⟩
  exact ⟨hf,hs,hd,hraw,hr,provided,ho,traverseFin_success spec.count.registers _ values hv,
    traverseFin_success (2*spec.count.registers) _ accesses ha,h.symm,checked⟩

theorem evalLdMatrix_of_data (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (d : LdMatrixData spec)
    (valid : d.Valid s next geometry thread environment oracle) :
    s.evalLdMatrix geometry thread environment oracle spec=.ok next := by
  rw [evalLdMatrix_eq_data_tail s geometry thread environment oracle spec d.raw d.address
    valid.format valid.space valid.destinations valid.rawPointer valid.addressResolved valid.providedRow valid.allLaneAddress]
  have hv:=traverseFin_of_success spec.count.registers _ d.values valid.values
  have ha:=traverseFin_of_success (2*spec.count.registers) _ d.accesses valid.accesses
  simp only [bind,Except.bind] at hv ha
  simp only [ldMatrixDataTail,valid.queryOrder,bind,Except.bind,hv,ha,pure,Except.pure]
  exact congrArg Except.ok valid.nextState.symm

#print axioms evalLdMatrix_data_provenance
#print axioms evalLdMatrix_of_data
end PTX.Model.MachineState


namespace PTX.Model.MachineState

theorem LdMatrixData.emitted_events {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    (d.next s geometry thread).events=s.events++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.ldMatrix (d.record s)⟩]++
      (List.finRange (2*spec.count.registers)).map (fun i=>
        ⟨.program ⟨geometry.threadId thread,s.instruction,i.val+1,(d.order.rank i).val+1⟩,
         .memory ⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.generic⟩,some (d.accesses i),none⟩⟩) := by
  exact writeRegisters_events _ spec.count.registers spec.destination (fun i=>.packedReal spec.format 2 (d.values i))

theorem LdMatrixData.result_register {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (distinct : ((List.finRange spec.count.registers).map spec.destination).Nodup) (i : Fin spec.count.registers) :
    (d.next s geometry thread).registers (spec.destination i)=some (.packedReal spec.format 2 (d.values i)) := by
  exact writeRegisters_lookup _ spec.count.registers spec.destination
    (fun i=>.packedReal spec.format 2 (d.values i)) distinct i

theorem ldMatrixDataAccess_provenance (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (values : Fin spec.count.registers → Fin 2 → ℝ)
    (i : Fin (2*spec.count.registers)) (access : MemoryAccess SymbolicByte)
    (h : ldMatrixDataAccess s geometry thread environment oracle spec values i=.ok access) :
    ∃ (baseValue : Scalar) (base : BitVec 64),
      readOracle oracle (s.query+1+spec.count.registers+i.val)=.ok baseValue ∧
      (pointerBits baseValue).mapError (fun _=>MachineFault.oracleType)=.ok base ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.space
        (base+BitVec.ofNat 64 (2*(ldMatrixSelection spec.count spec.transpose (geometry.threadId thread).lane
          ⟨i.val/2,by omega⟩ ⟨i.val%2,by omega⟩).column.val))
        ⟨spec.format.bytes,spec.format.bytes_positive,
          realBytes spec.format (values ⟨i.val/2,by omega⟩ ⟨i.val%2,by omega⟩)⟩=.ok access ∧
      access.footprint.space=.shared (geometry.threadId thread).cta := by
  unfold ldMatrixDataAccess at h
  obtain ⟨value,hvalue,h⟩:=ldData_bind_success _ _ _ h
  obtain ⟨base,hbase,h⟩:=ldData_bind_success _ _ _ h
  obtain ⟨actual,haccess,h⟩:=ldData_bind_success _ _ _ h
  by_cases hs : actual.footprint.space=.shared (geometry.threadId thread).cta
  · simp [hs,pure,Except.pure] at h
    subst actual
    exact ⟨value,base,hvalue,hbase,haccess,hs⟩
  · have bad : (actual.footprint.space != .shared (geometry.threadId thread).cta)=true := by
      simpa only [bne_iff_ne] using hs
    simp [bad,ldData_throw,Functor.map,Except.map] at h

#print axioms LdMatrixData.emitted_events
#print axioms LdMatrixData.result_register
#print axioms ldMatrixDataAccess_provenance
end PTX.Model.MachineState


namespace PTX.Model.MachineState

def LdMatrixData.controlEvent {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : Event SymbolicByte :=
  ⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.ldMatrix (d.record s)⟩

def LdMatrixData.readEvent {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (i : Fin (2*spec.count.registers)) : Event SymbolicByte :=
  ⟨.program ⟨geometry.threadId thread,s.instruction,i.val+1,(d.order.rank i).val+1⟩,
   .memory ⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.generic⟩,some (d.accesses i),none⟩⟩

theorem LdMatrixData.control_mem {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    d.controlEvent s geometry thread ∈ (d.next s geometry thread).events := by
  rw [d.emitted_events]
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem LdMatrixData.read_mem {spec : LdMatrixInstruction} (d : LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (i : Fin (2*spec.count.registers)) :
    d.readEvent s geometry thread i ∈ (d.next s geometry thread).events := by
  rw [d.emitted_events]
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem evalLdMatrix_source_of_protocol (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction) (g : ExecutionGraph SymbolicByte) (matching : LdMatrixMatching)
    (rules : g.LdMatrixProtocol geometry matching)
    (h : s.evalLdMatrix geometry thread environment oracle spec=.ok next) :
    ∃ d : LdMatrixData spec,d.Valid s next geometry thread environment oracle ∧
      ∀ id,g.ldMatrix? id=some (⟨geometry.threadId thread,s.instruction,0,0⟩,d.record s) →
        ∀ (matrix : Fin spec.count.registers) (half : Fin 2),
          let selection:=ldMatrixSelection spec.count spec.transpose (geometry.threadId thread).lane matrix half
          ∃ supplier supplierPoint supplierRecord address,
            g.ldMatrix? supplier=some (supplierPoint,supplierRecord) ∧
            supplierPoint.thread.lane=selection.addressLane ∧
            supplierRecord.address=some address ∧
            ⟨(d.accesses (ldMatrixComponentIndex spec.count matrix half)).footprint.space,
              (d.accesses (ldMatrixComponentIndex spec.count matrix half)).footprint.base⟩=
              (⟨address.space,address.offset+BitVec.ofNat 64 (2*selection.column.val)⟩ : ByteAddress) := by
  obtain ⟨d,hd⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec h
  refine ⟨d,hd,?_⟩
  intro id he matrix half
  exact ExecutionGraph.ldMatrix_source_has_actual_supplier g geometry matching rules id
    ⟨geometry.threadId thread,s.instruction,0,0⟩ (d.record s) he matrix half

#print axioms LdMatrixData.control_mem
#print axioms LdMatrixData.read_mem
#print axioms evalLdMatrix_source_of_protocol
end PTX.Model.MachineState
