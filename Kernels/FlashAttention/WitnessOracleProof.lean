
import Kernels.FlashAttention.CorrectnessProof
namespace FlashAttention.Witness
open PTX.Model

def readsPerKey (p : Params) : Nat:=2*p.d.toNat+1

/-- This expected-data oracle is constructed only for the existential
execution witness. The universal correctness proof does not assume it. -/
noncomputable def dataValue (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (thread : ThreadCoord (geometry p)) (offset : Nat) : ℝ :=
  if hr : row p thread<p.m.toNat then
    if hc : col p thread<p.d.toNat then
      let key:=offset/readsPerKey p
      let slot:=offset%readsPerKey p
      if hj : key<p.n.toNat then
        if slot<2*p.d.toNat then
          if hd : slot/2<p.d.toNat then
            if slot%2=0 then q ⟨row p thread,hr⟩ ⟨slot/2,hd⟩
            else k ⟨key,hj⟩ ⟨slot/2,hd⟩
          else 0
        else v ⟨key,hj⟩ ⟨col p thread,hc⟩
      else 0
    else 0
  else 0

noncomputable def oracle (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (thread : ThreadCoord (geometry p)) : Oracle :=
  fun query=>if hp : query<8 then .scalar (parameterExpectedValue p alpha ⟨query,hp⟩)
    else .scalar (.real .f32 (dataValue p q k v thread (query-8)))

theorem oracle_parameter (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) :
    oracle p q k v alpha thread slot.val=.scalar (parameterExpectedValue p alpha slot) := by
  simp [oracle,slot.isLt]

theorem cycle_quotient (key slot cycle : Nat) (bound : slot<cycle) :
    (key*cycle+slot)/cycle=key := by
  have positive : 0<cycle:=Nat.zero_lt_of_lt bound
  rw [Nat.add_comm,Nat.mul_comm key cycle,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt bound]
  omega

theorem cycle_remainder (key slot cycle : Nat) (bound : slot<cycle) :
    (key*cycle+slot)%cycle=slot := by
  simp [Nat.add_mod,Nat.mod_eq_of_lt bound]

theorem oracle_q (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (d : Fin p.d.toNat) :
    oracle p q k v alpha thread (8+key.val*readsPerKey p+2*d.val)=
      .scalar (.real .f32 (q ⟨row p thread,hr⟩ d)) := by
  have slotBound : 2*d.val<readsPerKey p:=by unfold readsPerKey;have hd:=d.isLt;omega
  have queryBound : ¬8+key.val*readsPerKey p+2*d.val<8:=by omega
  have offset : (8+key.val*readsPerKey p+2*d.val)-8=key.val*readsPerKey p+2*d.val:=by omega
  simp [oracle,queryBound,offset,dataValue,hr,hc,cycle_quotient _ _ _ slotBound,
    cycle_remainder _ _ _ slotBound,key.isLt,show 2*d.val<2*p.d.toNat by have hd:=d.isLt;omega,d.isLt]

theorem oracle_k (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (d : Fin p.d.toNat) :
    oracle p q k v alpha thread (8+key.val*readsPerKey p+2*d.val+1)=
      .scalar (.real .f32 (k key d)) := by
  have slotBound : 2*d.val+1<readsPerKey p:=by unfold readsPerKey;have hd:=d.isLt;omega
  have queryBound : ¬8+key.val*readsPerKey p+2*d.val+1<8:=by omega
  have offset : (8+key.val*readsPerKey p+2*d.val+1)-8=key.val*readsPerKey p+(2*d.val+1):=by omega
  have inner : (2*d.val+1)/2=d.val:=by omega
  have parity : (2*d.val+1)%2=1:=by omega
  simp [oracle,queryBound,offset,dataValue,hr,hc,cycle_quotient _ _ _ slotBound,
    cycle_remainder _ _ _ slotBound,key.isLt,inner,parity,
    show 2*d.val+1<2*p.d.toNat by have hd:=d.isLt;omega,d.isLt]

theorem oracle_v (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (key : Fin p.n.toNat) :
    oracle p q k v alpha thread (8+key.val*readsPerKey p+2*p.d.toNat)=
      .scalar (.real .f32 (v key ⟨col p thread,hc⟩)) := by
  have slotBound : 2*p.d.toNat<readsPerKey p:=by unfold readsPerKey;omega
  have queryBound : ¬8+key.val*readsPerKey p+2*p.d.toNat<8:=by omega
  have offset : (8+key.val*readsPerKey p+2*p.d.toNat)-8=key.val*readsPerKey p+2*p.d.toNat:=by omega
  simp [oracle,queryBound,offset,dataValue,hr,hc,cycle_quotient _ _ _ slotBound,
    cycle_remainder _ _ _ slotBound,key.isLt]

theorem expected_parameter_typed (p : Params) (alpha : ℝ) (slot : ParameterSlot) :
    (slotType slot).accepts (parameterExpectedValue p alpha slot) := by
  fin_cases slot <;> simp [slotType,parameterExpectedValue,ScalarType.accepts,IntegerWidth.bits]

theorem expected_parameter_encoding (p : Params) (alpha : ℝ) (slot : ParameterSlot) :
    ∃ encoded,encodeMemoryValue (slotType slot) (parameterExpectedValue p alpha slot)=some encoded := by
  fin_cases slot <;> exact ⟨_,rfl⟩

noncomputable def parameterAnswer (p : Params) (alpha : ℝ) (slot : ParameterSlot) : ParameterAnswer slot :=
  let encoded:=Classical.choose (expected_parameter_encoding p alpha slot)
  let encoding:=Classical.choose_spec (expected_parameter_encoding p alpha slot)
  ⟨parameterExpectedValue p alpha slot,encoded,
    parameter_encoding_size slot _ encoded (expected_parameter_typed p alpha slot) encoding,
    expected_parameter_typed p alpha slot,encoding⟩

theorem run_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (answers : ∀ slot,ParameterAnswer slot)
    (ho : ∀ slot,O slot.val=.scalar (answers slot).value) :
    ∀ count,count≤8 → runState p profile thread O count=parameterPrefix p thread answers count := by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<8:=by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    let s:=parameterPrefix p thread answers count
    obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread answers count (by omega)
    have hstep:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O count
      s (parameterResult p thread s slot (answers slot).value (answers slot).encoded (answers slot).size)
      (.load (parameterLoad slot)) (ih (by omega)) hs (by rw [hpc];exact source_parameter_fetch slot)
      (actual_parameter_load p thread s slot (answers slot).value (answers slot).encoded
        (answers slot).size (answers slot).typed (answers slot).encoding O (by rw [hq];exact ho slot))
    simpa only [parameterPrefix,hlt,reduceDIte] using hstep

theorem witness_parameter_prefix (p : Params) (profile : MachineProfile)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (thread : ThreadCoord (geometry p)) (count : Nat) (bound : count≤8) :
    runState p profile thread (oracle p q k v alpha thread) count=
      parameterPrefix p thread (parameterAnswer p alpha) count :=
  run_parameter_prefix p profile thread (oracle p q k v alpha thread) (parameterAnswer p alpha)
    (oracle_parameter p q k v alpha thread) count bound

#print axioms oracle_parameter
#print axioms cycle_quotient
#print axioms cycle_remainder
#print axioms oracle_q
#print axioms oracle_k
#print axioms oracle_v
#print axioms expected_parameter_typed
#print axioms expected_parameter_encoding
#print axioms run_parameter_prefix
#print axioms witness_parameter_prefix
end FlashAttention.Witness
