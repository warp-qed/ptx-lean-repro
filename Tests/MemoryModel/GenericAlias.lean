import Common.PTX.MemoryModel.Consistency
namespace PTX.Model.Tests.GenericAlias
open ExecutionGraph

def thread : ThreadId:=⟨⟨⟨0,0,0⟩,0⟩,0,⟨0,by decide⟩⟩
def point (instruction : Nat) : ProgramPoint:=⟨thread,instruction,0,0⟩
def sourceAddress : ByteAddress:=⟨.global 0,0⟩
def aliasAddress : ByteAddress:=⟨.global 0,16⟩
def byte : PhysicalByte:=⟨0,0⟩
def sourceAccess : MemoryAccess (BitVec 8):=
  ⟨⟨.global 0,0,4,by decide,by decide⟩,fun _=>1⟩
def aliasAccess : MemoryAccess (BitVec 8):=
  ⟨⟨.global 0,16,4,by decide,by decide⟩,fun _=>0⟩
def write : MemoryOperation (BitVec 8):=
  ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some sourceAccess⟩
def read : MemoryOperation (BitVec 8):=
  ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some aliasAccess,none⟩

/-- Three ordinary operation records from the alias-fence litmus. The
relations encode a hypothesized stale source for the final read. This is a
memory-law regression, not a constructed complete kernel/Observer witness. -/
def graph : ExecutionGraph (BitVec 8):=
  {events:=[⟨.program (point 1),.memory write⟩,
      ⟨.program (point 2),.aliasFence⟩,⟨.program (point 3),.memory read⟩]
   layout:=fun address=>match address.space with
     | .global 0=>
       if address.offset.toNat<4 then some ⟨0,address.offset.toNat⟩
       else if 16≤address.offset.toNat ∧ address.offset.toNat<20 then
         some ⟨0,address.offset.toNat-16⟩ else none
     | _=>none
   initial:=fun _=>0
   rf:=fun b source id=>b.allocation=0 ∧ b.offset<4 ∧ source=.initial ∧ id=2
   co:=fun b first last=>b.allocation=0 ∧ b.offset<4 ∧ first=.initial ∧ last=.event 0
   sc:=fun _ _=>False}

theorem distinct_virtual_addresses_same_physical_byte :
    sourceAddress≠aliasAddress ∧ graph.layout sourceAddress=some byte ∧
      graph.layout aliasAddress=some byte := by
  constructor
  · decide
  constructor <;> rfl

theorem integrated_alias_cause (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    graph.wgmmaAwareCause barriers mbarriers byte 0 2 := by
  have source : graph.accessesAddress 0 sourceAddress byte :=
    ⟨rfl,write,sourceAccess,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  have destination : graph.accessesAddress 2 aliasAddress byte :=
    ⟨rfl,read,aliasAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  have firstPo : graph.po 0 1:=⟨point 1,point 2,rfl,rfl,rfl,by decide⟩
  have lastPo : graph.po 1 2:=⟨point 2,point 3,rfl,rfl,rfl,by decide⟩
  have first:=graph.copy_aware_base_subset_wgmma_base barriers mbarriers
    (graph.po_into_copy_aware_base barriers mbarriers firstPo)
  have last:=graph.copy_aware_base_subset_wgmma_base barriers mbarriers
    (graph.po_into_copy_aware_base barriers mbarriers lastPo)
  have preserved:=graph.generic_alias_proxy_preserved_base
    (graph.wgmmaAwareBaseCausality barriers mbarriers) byte 0 1 2 sourceAddress aliasAddress
    source destination ⟨write,rfl,rfl⟩ ⟨read,rfl,rfl⟩
    ⟨.program (point 2),.aliasFence⟩ rfl rfl first last (Rel.tc_trans first last)
  exact Or.inl (Or.inl (Or.inl (Or.inl preserved)))

theorem stale_initial_source_violates_actual_causality
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    ¬graph.toByteGraph.CausalityWriteBeforeRead (graph.wgmmaAwareCause barriers mbarriers) := by
  intro law
  have written : graph.toByteGraph.writes 0 byte (1:BitVec 8):=
    ⟨write,rfl,sourceAccess,rfl,sourceAddress,rfl,rfl⟩
  have loaded : graph.toByteGraph.readsByte 2 byte:=
    ⟨(0:BitVec 8),read,rfl,aliasAccess,rfl,aliasAddress,rfl,rfl⟩
  exact law 0 2 byte .initial 1 written loaded (integrated_alias_cause barriers mbarriers)
    (by exact ⟨rfl,by decide,rfl,rfl⟩) (by exact ⟨rfl,by decide,rfl,rfl⟩)

#print axioms distinct_virtual_addresses_same_physical_byte
#print axioms integrated_alias_cause
#print axioms stale_initial_source_violates_actual_causality
end PTX.Model.Tests.GenericAlias
