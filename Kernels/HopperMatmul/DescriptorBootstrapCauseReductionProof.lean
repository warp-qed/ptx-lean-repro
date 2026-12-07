import Common.PTX.WgmmaReadCompletionRules
import Kernels.HopperMatmul.DescriptorBootstrapCauseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem AccessPair.write_not_generic {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ¬g.memoryProxy pair.writeId .generic:=by
  rintro ⟨operation,here,proxy⟩
  have eq : operation=pair.writeOperation:=Option.some.inj (here.symm.trans pair.write_operation)
  subst operation
  change Proxy.async=Proxy.generic at proxy
  cases proxy

theorem AccessPair.read_not_generic {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ¬g.memoryProxy pair.readId .generic:=by
  rintro ⟨operation,here,proxy⟩
  have eq : operation=pair.readOperation:=Option.some.inj (here.symm.trans pair.read_operation)
  subst operation
  change Proxy.async=Proxy.generic at proxy
  cases proxy

theorem AccessPair.write_not_wgmma_read {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ∀ operation,¬g.wgmmaReadOf operation pair.writeId:=by
  rintro operation ⟨issue,memory,issued,effect,here,load,attributes⟩
  have eq : memory=pair.writeOperation:=Option.some.inj (here.symm.trans pair.write_operation)
  subst memory
  change MemoryOperationKind.store=MemoryOperationKind.load at load
  cases load

/-- Exhaust the original eight proxy/completion cases. For these actual
async endpoints retain the ordinary proxy-preserved base, bulk completion
and the actual TMA-to-WGMMA acquiring-completion alternatives. -/
theorem AccessPair.forward_cause_cases {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte) :
    g.wgmmaAwareCause barriers mbarriers byte pair.writeId pair.readId ↔
      g.proxyPreservedBaseFor (g.wgmmaAwareBaseCausality barriers mbarriers) byte pair.writeId pair.readId ∨
      g.bulkCompletionCause mbarriers (g.wgmmaAwareBaseCausality barriers mbarriers) byte pair.writeId pair.readId ∨
      g.bulkToWgmmaCause mbarriers (g.wgmmaAwareBaseCausality barriers mbarriers) byte pair.writeId pair.readId:=by
  rw [pair.write_cause_iff_proxy]
  constructor
  · rintro (base | bulk | group | copy | bulkWg | copyWg | completeWg | descriptor)
    · exact Or.inl base
    · exact Or.inr (Or.inl bulk)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dst,_⟩:=group
      exact False.elim (pair.read_not_generic dst)
    · obtain ⟨_,_,_,_,_,_,_,dst,_⟩:=copy
      exact False.elim (pair.read_not_generic dst)
    · exact Or.inr (Or.inr bulkWg)
    · obtain ⟨_,_,_,_,_,_,_,_,_,src,_⟩:=copyWg
      exact False.elim (pair.write_not_generic src)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_⟩:=completeWg
      exact False.elim (pair.read_not_generic dst)
    · obtain ⟨_,_,_,_,_,_,dst,_⟩:=descriptor
      exact False.elim (pair.read_not_generic dst)
  · rintro (base | bulk | bulkWg)
    · exact Or.inl base
    · exact Or.inr (Or.inl bulk)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bulkWg))))

/-- In the reverse direction even the incoming-TMA publication alternative
cannot originate at a WGMMA input under the original identity rules.
The complete original proxy-preserved base remains. -/
theorem AccessPair.reverse_cause_cases {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte)
    (identities : g.AsyncIdentityRules) (operation : Nat) (readOf : g.wgmmaReadOf operation pair.readId) :
    g.wgmmaAwareCause barriers mbarriers byte pair.readId pair.writeId ↔
      g.proxyPreservedBaseFor (g.wgmmaAwareBaseCausality barriers mbarriers) byte pair.readId pair.writeId:=by
  rw [pair.read_cause_iff_proxy]
  constructor
  · rintro (base | bulk | group | copy | bulkWg | copyWg | completeWg | descriptor)
    · exact base
    · obtain ⟨waitId,_,_,acquired,_⟩:=bulk
      exact False.elim (g.wgmma_read_no_bulk_acquiring_completion identities mbarriers
        operation pair.readId waitId readOf acquired)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dst,_⟩:=group
      exact False.elim (pair.write_not_generic dst)
    · obtain ⟨_,_,_,_,_,_,_,dst,_⟩:=copy
      exact False.elim (pair.write_not_generic dst)
    · obtain ⟨_,operation,_,_,_,read,_⟩:=bulkWg
      exact False.elim (pair.write_not_wgmma_read operation read)
    · obtain ⟨_,_,_,_,_,_,_,_,_,src,_⟩:=copyWg
      exact False.elim (pair.read_not_generic src)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_⟩:=completeWg
      exact False.elim (pair.write_not_generic dst)
    · obtain ⟨_,_,_,_,_,_,dst,_⟩:=descriptor
      exact False.elim (pair.write_not_generic dst)
  · exact Or.inl

#print axioms AccessPair.write_not_generic
#print axioms AccessPair.read_not_generic
#print axioms AccessPair.write_not_wgmma_read
#print axioms AccessPair.forward_cause_cases
#print axioms AccessPair.reverse_cause_cases
end HopperMatmul.DescriptorBootstrap
