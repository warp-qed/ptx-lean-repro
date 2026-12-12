import Kernels.ScalarMatmul.NativeInputFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem consistent_history_product (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (raw : RawParameters)
    (hpa : raw.aPtr=p.a) (hpb : raw.bPtr=p.b) (hn : raw.n=p.n) (hk : raw.k=p.k)
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (history : List IterationData)
    (valid : HistoryValid p thread (e.execution.oracle thread) (raw.entry p thread)
      raw.k (raw.a0 p thread) (raw.b0 p thread) raw.stride history)
    (hEvents : ∀ event∈historyEvents p thread 28 history,∃ id : Nat,e.events[id]?=some event) :
    historyAccumulator history=
      partialProduct p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ history.length := by
  revert valid hEvents
  induction history with
  | nil=>
    intro valid hEvents
    simp [historyAccumulator,partial_product_zero]
  | cons data earlier ih=>
    intro valid hEvents
    obtain ⟨previousValid,hlt,hoa,hob,haccessA,haccessB⟩:=valid
    have hj : earlier.length<p.k.toNat := by simpa only [hk] using hlt
    have hia : row p thread*p.k.toNat+earlier.length<p.elements .a := matrix_cell_lt hr hj
    have hib : earlier.length*p.n.toNat+col p thread<p.elements .b := matrix_cell_lt hj hc
    have haActual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .a (row p thread*p.k.toNat+earlier.length))
        ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA := by
      simpa only [RawParameters.a0,hpa,hk,input_a_pointer_closed p thread pre.rowNoWrap] using haccessA
    have hbActual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .b (earlier.length*p.n.toNat+col p thread))
        ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB := by
      simpa only [RawParameters.b0,RawParameters.stride,hpb,hn,
        input_b_pointer_closed p thread pre.colNoWrap] using haccessB
    have haAccess : data.readA=bufferAccess p .a
        ⟨row p thread*p.k.toNat+earlier.length,hia⟩ data.a (pre.noWrap .a) :=
      Except.ok.inj (haActual.symm.trans (buffer_access_valid p initial a b pre thread
        .a ⟨row p thread*p.k.toNat+earlier.length,hia⟩ data.a))
    have hbAccess : data.readB=bufferAccess p .b
        ⟨earlier.length*p.n.toNat+col p thread,hib⟩ data.b (pre.noWrap .b) :=
      Except.ok.inj (hbActual.symm.trans (buffer_access_valid p initial a b pre thread
        .b ⟨earlier.length*p.n.toNat+col p thread,hib⟩ data.b))
    obtain ⟨ida,haEvent⟩:=hEvents (inputEvent p thread (28+9*earlier.length+2) data.readA)
      (by simp [historyEvents])
    obtain ⟨idb,hbEvent⟩:=hEvents (inputEvent p thread (28+9*earlier.length+3) data.readB)
      (by simp [historyEvents])
    rw [haAccess] at haEvent
    rw [hbAccess] at hbEvent
    have haValue:=consistent_input_a_value p profile initial a b pre larger extension e consistent complete thread
      ⟨row p thread,hr⟩ ⟨earlier.length,hj⟩ data.a ida (28+9*earlier.length+2) hia haEvent
    have hbValue:=consistent_input_b_value p profile initial a b pre larger extension e consistent complete thread
      ⟨earlier.length,hj⟩ ⟨col p thread,hc⟩ data.b idb (28+9*earlier.length+3) hib hbEvent
    have previousEvents : ∀ event∈historyEvents p thread 28 earlier,∃ id : Nat,e.events[id]?=some event := by
      intro event hmem
      apply hEvents event
      exact List.mem_append_left _ hmem
    rw [historyAccumulator,haValue,hbValue,ih previousValid previousEvents]
    exact (partial_product_step p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ earlier.length hj).symm

theorem consistent_active_product (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (e.execution.oracle thread)) (ha : d.LaunchArguments p)
    (hfinal : e.execution.finalState thread=d.finalState p thread)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat),
      historyAccumulator history=product p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ := by
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre larger extension e consistent complete thread d ha
  obtain ⟨hr,hc,hi,hwrite⟩:=
    consistent_active_output_access p profile initial a b pre larger extension e consistent complete thread d hd ha history write ho
  have valid:=hd
  simp only [ThreadData.Valid,ho] at valid
  obtain ⟨hrow,hcol,hlen,hhistory,haccess⟩:=valid
  have hresult:=consistent_history_product p profile initial a b pre larger extension e consistent complete thread d.parameters
    hpa hpb hn hk hr hc history hhistory
    (fun event hmem=>complete_history_event_in_observed p profile initial a b pre larger extension e thread d hd hfinal history write ho event hmem)
  rw [hlen,hk,partial_product_final] at hresult
  exact ⟨hr,hc,hresult⟩

#print axioms consistent_history_product
#print axioms consistent_active_product


end
end ScalarMatmul.NativeFrame
