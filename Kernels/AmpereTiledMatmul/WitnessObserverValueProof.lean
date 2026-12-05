import Kernels.AmpereTiledMatmul.WitnessCObserverSourceProof
import Kernels.AmpereTiledMatmul.WitnessOutputAllBytesProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem global_byte_allocation (p : Params) (device : Nat) (raw : BitVec 64) (byte : PhysicalByte)
    (mapped : (memory p).layout ⟨.global device,raw⟩=some byte) :
    (byte.allocation=0 ∨ byte.allocation=1 ∨ byte.allocation=2) ∧
      (byte.allocation=2 → byte.offset<4*(p.m.toNat*p.n.toNat)) := by
  simp only [memory] at mapped
  split at mapped
  · split at mapped
    · cases mapped
      exact ⟨Or.inl rfl,by intro impossible;cases impossible⟩
    · split at mapped
      · cases mapped
        exact ⟨Or.inr (Or.inl rfl),by intro impossible;cases impossible⟩
      · split at mapped
        · rename_i inside
          cases mapped
          refine ⟨Or.inr (Or.inr rfl),?_⟩
          intro _
          change raw.toNat-p.c.toNat<4*(p.m.toNat*p.n.toNat)
          change p.c.toNat≤raw.toNat ∧ raw.toNat<p.c.toNat+4*(p.m.toNat*p.n.toNat) at inside
          omega
        · cases mapped
  · cases mapped

theorem ranked_observer_read_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (read : Nat) (site : GlobalObservationSite)
    (member : site∈(observed p profile initial a b pre).domain.sites)
    (found : (rankedGraph p (observed p profile initial a b pre)).event? read=some
      (observerEvent p.launch site (finalByte p initial a b site.physical)))
    (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (physical : (MemoryAccess.mk (singletonFootprint site.address)
      (fun _=>finalByte p initial a b site.physical)).atPhysical (memory p).layout byte value)
    (selected : (rankedGraph p (observed p profile initial a b pre)).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  let e:=observed p profile initial a b pre
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  have resolved : (memory p).layout site.address=some site.physical:=e.domain.resolved site member
  obtain ⟨sameByte,sameValue⟩:=observer_access_physical_unique (memory p).layout site
    (finalByte p initial a b site.physical) byte value resolved physical
  subst byte
  subst value
  obtain ⟨device,space⟩:=e.domain.global site member
  have bounds : (site.physical.allocation=0 ∨ site.physical.allocation=1 ∨ site.physical.allocation=2) ∧
      (site.physical.allocation=2 → site.physical.offset<4*(p.m.toNat*p.n.toNat)):=by
    have mapped : (memory p).layout ⟨.global device,site.address.offset⟩=some site.physical:=by
      have addressEq : site.address=⟨.global device,site.address.offset⟩:=
        congrArg₂ ByteAddress.mk space rfl
      rw [← addressEq]
      exact resolved
    exact global_byte_allocation p device site.address.offset site.physical mapped
  by_cases output : site.physical.allocation=2
  · have inside:=bounds.2 output
    let offset : Fin (4*(p.m.toNat*p.n.toNat)):=⟨site.physical.offset,inside⟩
    obtain ⟨thread,active,i,current,here,written⟩:=actual_all_C_bytes p profile initial a b pre offset w
    have byteEq : site.physical=⟨2,offset.val⟩:=
      congrArg₂ PhysicalByte.mk output rfl
    rw [← byteEq] at written
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    have chosen:=ranked_C_observer_source p profile c i current read
      (observerEvent p.launch site (finalByte p initial a b site.physical)) p.launch site.address
      site.physical (matrixByte .f32 false p.m.toNat p.n.toNat (product p a b) offset)
      here written output found rfl
    have sourceEq : source=.event current:=selected.1.trans chosen
    rw [sourceEq]
    have finalValue : finalByte p initial a b site.physical=
        matrixByte .f32 false p.m.toNat p.n.toNat (product p a b) offset:=by
      simp only [finalByte,output,ite_true,inside,↓reduceDIte,offset]
      congr 1 <;> apply Fin.ext <;> rfl
    rw [finalValue]
    exact written
  · have unwritten : ∀ id written,¬g.toByteGraph.writes id site.physical written:=by
      intro id written actual
      have allowed:=graph_write_allocation p profile initial a b pre w id site.physical written actual
      rcases bounds.1 with zero|one|two <;> rcases allowed with two'|large <;> omega
    have chosen:=ranked_selected_initial_of_unwritten p e site.physical read unwritten
    have sourceEq : source=.initial:=selected.1.trans chosen
    rw [sourceEq]
    exact (final_byte_outside_C p initial a b site.physical output).symm

/-- All original byte reads, including every actual completion Observer,
satisfy the original value rule on this one constructed graph. -/
theorem ranked_value_agreement (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.ValueAgreement (rankedGraph p e).po ((rankedWitness p e).cause e) := by
  dsimp only
  let e:=observed p profile initial a b pre
  let w:=rankedWitness p e
  intro read byte source value reading _ selected
  obtain ⟨operation,actual,access,accessRead,physical⟩:=reading
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc read operation actual with
    ⟨thread,event,member,here,hasMemory⟩|⟨site,member,operationEq,here⟩
  · exact ranked_native_read_value p profile initial a b pre thread read event operation access
      member here hasMemory accessRead byte value source physical selected
  · rw [operationEq] at accessRead
    cases accessRead
    exact ranked_observer_read_value p profile initial a b pre read site member here
      byte value source physical selected

#print axioms ranked_observer_read_value
#print axioms ranked_value_agreement
end AmpereTiledMatmul.Witness
