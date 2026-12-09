import Common.PTX.Events.Event
import Common.Proof.Correspondence.ConflictSpecification

namespace PTX.Model.Tests.EventAddressContexts

/-- Relation-level common-graph regressions for distinct launch address
contexts. These are not complete PTX executions or hardware-history claims. -/
def firstAddress : ByteAddress:=⟨.global 0,0⟩
def aliasAddress : ByteAddress:=⟨.global 0,64⟩
def firstPhysical : PhysicalByte:=⟨100,0⟩
def secondPhysical : PhysicalByte:=⟨200,0⟩

def firstAccess (value : Nat) : MemoryAccess Nat:=
  ⟨⟨.global 0,0,1,by decide,by decide⟩,fun _=>value⟩
def aliasAccess (value : Nat) : MemoryAccess Nat:=
  ⟨⟨.global 0,64,1,by decide,by decide⟩,fun _=>value⟩

def writer : MemoryOperation Nat:=
  ⟨.observer ⟨0,0⟩,.store,⟨.relaxed,some .sys,.generic⟩,none,some (firstAccess 1)⟩
def reader (access : MemoryAccess Nat) : MemoryOperation Nat:=
  ⟨.observer ⟨0,1⟩,.load,⟨.relaxed,some .sys,.generic⟩,some access,none⟩

def firstLayout : Layout:=fun address=>if address=firstAddress then some firstPhysical else none
def aliasLayout : Layout:=fun address=>if address=aliasAddress then some firstPhysical else none
def secondLayout : Layout:=fun address=>if address=firstAddress then some secondPhysical else none

def aliasGraph : ByteGraph Nat:=
  {layout:=firstLayout,initial:=fun _=>0,
   operation:=fun id=>if id=0 then some writer else if id=1 then some (reader (aliasAccess 1)) else none,
   rf:=fun byte source read=>byte=firstPhysical ∧ source=.event 0 ∧ read=1,
   co:=fun byte source target=>byte=firstPhysical ∧ source=.initial ∧ target=.event 0,
   eventLayouts:=some (fun id=>if id=1 then aliasLayout else firstLayout)}

def splitGraph : ByteGraph Nat:=
  {layout:=firstLayout,initial:=fun byte=>if byte=secondPhysical then 2 else 0,
   operation:=fun id=>if id=0 then some writer else if id=1 then some (reader (firstAccess 2)) else none,
   rf:=fun byte source read=>byte=secondPhysical ∧ source=.initial ∧ read=1,
   co:=fun byte source target=>byte=firstPhysical ∧ source=.initial ∧ target=.event 0,
   eventLayouts:=some (fun id=>if id=1 then secondLayout else firstLayout)}

/-- A later virtual alias resolves through its own context to the actual
earlier write's physical source,which the fallback layout does not map. -/
theorem alias_read_uses_its_event_context : aliasGraph.reads 1 firstPhysical 1 := by
  exact ⟨_,rfl,_,rfl,aliasAddress,rfl,rfl⟩

theorem historical_source_retains_its_original_context :
    aliasGraph.sourceValue firstPhysical (.event 0) 1 := by
  exact ⟨_,rfl,_,rfl,firstAddress,rfl,rfl⟩

/-- Equal virtual addresses in two contexts need not identify one physical
byte. The common graph must not substitute one endpoint's layout for both. -/
theorem distinct_context_read_uses_second_physical :
    splitGraph.reads 1 secondPhysical 2 := by
  exact ⟨_,rfl,_,rfl,firstAddress,rfl,rfl⟩

private theorem write_physical (byte : PhysicalByte) (value : Nat)
    (actual : splitGraph.writes 0 byte value) : byte=firstPhysical := by
  obtain ⟨operation,_,access,_,address,_,mapped⟩:=actual
  change (if address=firstAddress then some firstPhysical else none)=some byte at mapped
  split at mapped
  · exact (Option.some.inj mapped).symm
  · cases mapped

private theorem read_physical (byte : PhysicalByte) (value : Nat)
    (actual : splitGraph.reads 1 byte value) : byte=secondPhysical := by
  obtain ⟨operation,_,access,_,address,_,mapped⟩:=actual
  change (if address=firstAddress then some secondPhysical else none)=some byte at mapped
  split at mapped
  · exact (Option.some.inj mapped).symm
  · cases mapped

private theorem no_read_at_store (byte : PhysicalByte) (value : Nat) :
    ¬splitGraph.reads 0 byte value := by
  rintro ⟨operation,found,access,selected,_⟩
  change some writer=some operation at found
  cases Option.some.inj found
  cases selected

private theorem no_write_at_load (byte : PhysicalByte) (value : Nat) :
    ¬splitGraph.writes 1 byte value := by
  rintro ⟨operation,found,access,selected,_⟩
  change some (reader (firstAccess 2))=some operation at found
  cases Option.some.inj found
  cases selected

theorem equal_virtual_ranges_still_overlap :
    splitGraph.VirtualConflictSpecification 0 1 := by
  refine ⟨by decide,?_,Or.inl ⟨writer,firstAccess 1,rfl,rfl⟩⟩
  exact ⟨writer,reader (firstAccess 2),firstAccess 1,firstAccess 2,
    rfl,rfl,Or.inr rfl,Or.inl rfl,firstAddress,by decide,by decide⟩

/-- This is why the old virtual-only equivalence keeps its fixed-layout
premise. It is a graph-representation boundary,not a hardware allowed test. -/
theorem equal_virtual_ranges_need_not_physically_conflict :
    ¬splitGraph.conflict 0 1 := by
  rintro ⟨byte,_,_,facets⟩
  rcases facets with ⟨⟨written,write⟩,(⟨readValue,read⟩ | ⟨other,writeOther⟩)⟩ |
    ⟨⟨readValue,read⟩,_⟩
  · have impossible : firstPhysical=secondPhysical:=
      (write_physical byte written write).symm.trans (read_physical byte readValue read)
    exact (by decide : firstPhysical≠secondPhysical) impossible
  · exact no_write_at_load byte other writeOther
  · exact no_read_at_store byte readValue read

#print axioms alias_read_uses_its_event_context
#print axioms historical_source_retains_its_original_context
#print axioms equal_virtual_ranges_need_not_physically_conflict
end PTX.Model.Tests.EventAddressContexts
