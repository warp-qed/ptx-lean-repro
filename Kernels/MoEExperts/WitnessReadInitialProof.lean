import Kernels.MoEExperts.ThreadEventStructureProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def inputOperation (p : Params) (thread : ThreadCoord (geometry p)) (access : MemoryAccess SymbolicByte) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩

theorem witness_history_event_cases (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (count : Nat) (bound : count≤p.arena.d.toNat) (event : Event SymbolicByte)
    (member : event∈historyEvents p thread 39
      (witnessHistory p initial routes inputs weights pre thread hr hc count bound)) :
    ∃ k : Fin p.arena.d.toNat,k.val<count ∧
      (event=inputEvent p thread (39+9*k.val+2) (witnessIteration p initial routes inputs weights pre thread hr hc k).readA ∨
       event=inputEvent p thread (39+9*k.val+3) (witnessIteration p initial routes inputs weights pre thread hr hc k).readB):=by
  induction count with
  | zero=>simp [witnessHistory,historyEvents] at member
  | succ count ih=>
    simp only [witnessHistory,historyEvents] at member
    rw [witness_history_length] at member
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with old|rfl|rfl
    · obtain ⟨k,before,kind⟩:=ih (by omega) old
      exact ⟨k,by omega,kind⟩
    · exact ⟨⟨count,by omega⟩,by change count<count+1;omega,Or.inl rfl⟩
    · exact ⟨⟨count,by omega⟩,by change count<count+1;omega,Or.inr rfl⟩

theorem witness_parameter_read_initial (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (slot : ParameterSlot) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess p slot (parameterArguments p slot).encoded (parameterArguments p slot).size).atPhysical
      (memory p).layout byte value) : byte.allocation=3 ∧ value=initial byte:=by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have resolved:=parameter_byte_resolves p slot (parameterArguments p slot).encoded (parameterArguments p slot).size i
  have equal:=Option.some.inj (hl.symm.trans resolved)
  refine ⟨congrArg PhysicalByte.allocation equal,?_⟩
  rw [equal]
  exact hv.symm.trans (pre_parameter_bytes p initial routes inputs weights pre slot i).symm

theorem witness_route_read_initial (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (witnessRoute p initial routes inputs weights pre thread hr).atPhysical (memory p).layout byte value) :
    byte.allocation=2 ∧ value=initial byte:=by
  obtain ⟨j,equal,payload⟩:=buffer_access_physical p initial routes inputs weights pre 0 ⟨row p thread,hr⟩
    (integerBytes 4 (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val)) byte value h
  refine ⟨by rw [equal];rfl,?_⟩
  rw [equal]
  exact payload.trans (pre.routes ⟨row p thread,hr⟩ j).symm

theorem witness_x_read_initial (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (witnessIteration p initial routes inputs weights pre thread hr hc k).readA.atPhysical
      (memory p).layout byte value) :
    byte.allocation=4 ∧ value=initial byte:=by
  obtain ⟨j,equal,payload⟩:=buffer_access_physical p initial routes inputs weights pre 1
    ⟨row p thread*p.arena.d.toNat+k.val,matrix_cell_lt hr k.isLt⟩
    (realBytes .f32 (inputs ⟨row p thread,hr⟩ k)) byte value h
  refine ⟨by rw [equal];rfl,?_⟩
  rw [equal]
  exact payload.trans (pre.inputs ⟨row p thread,hr⟩ k j).symm

theorem witness_weight_read_initial (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (witnessIteration p initial routes inputs weights pre thread hr hc k).readB.atPhysical
      (memory p).layout byte value) :
    byte.allocation=5+(expertIndex p thread pre.expertGrids).val ∧ value=initial byte:=by
  obtain ⟨j,equal,payload⟩:=buffer_access_physical p initial routes inputs weights pre
    (weightBuffer p thread pre.expertGrids)
    ⟨k.val*p.arena.h.toNat+col p thread,by rw [weight_buffer_elements];exact matrix_cell_lt k.isLt hc⟩
    (realBytes .f32 (weights (expertIndex p thread pre.expertGrids) k ⟨col p thread,hc⟩)) byte value h
  rw [weight_buffer_allocation] at equal
  refine ⟨congrArg PhysicalByte.allocation equal,?_⟩
  rw [equal]
  exact payload.trans (pre.weights (expertIndex p thread pre.expertGrids) k ⟨col p thread,hc⟩ j).symm

#print axioms witness_history_event_cases
#print axioms witness_parameter_read_initial
#print axioms witness_route_read_initial
#print axioms witness_x_read_initial
#print axioms witness_weight_read_initial
end MoEExperts
