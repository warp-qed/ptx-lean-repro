import Kernels.MoEPipeline.Arena
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 1000000

def Arena.site (arena : Arena) (buffer : Buffer) (delta : Fin (arena.byteLength buffer)) :
    GlobalObservationSite :=
  ⟨⟨.global arena.device,BitVec.ofNat 64 ((arena.pointer buffer).toNat+delta.val)⟩,
    ⟨allocation buffer,delta.val⟩⟩
def Arena.sites (arena : Arena) : List GlobalObservationSite :=
  (List.finRange 9).flatMap (fun buffer=>
    (List.finRange (arena.byteLength buffer)).map (arena.site buffer))

theorem Arena.site_mem (arena : Arena) (buffer : Buffer) (delta : Fin (arena.byteLength buffer)) :
    arena.site buffer delta∈arena.sites := by
  apply List.mem_flatMap.mpr
  refine ⟨buffer,by simp,?_⟩
  exact List.mem_map.mpr ⟨delta,by simp,rfl⟩

theorem Arena.sites_unique (arena : Arena) :
    (arena.sites.map GlobalObservationSite.physical).Nodup := by
  simp only [Arena.sites,List.map_flatMap,List.map_map]
  apply List.nodup_flatMap.mpr
  constructor
  · intro buffer _
    apply (List.nodup_finRange (arena.byteLength buffer)).map
    intro first last same
    apply Fin.ext
    exact congrArg PhysicalByte.offset same
  · apply List.Pairwise.imp _ (List.nodup_finRange 9)
    intro first last different byte ha hb
    obtain ⟨a,_,eqA⟩:=List.mem_map.mp ha
    obtain ⟨b,_,eqB⟩:=List.mem_map.mp hb
    have sameAllocation:=congrArg PhysicalByte.allocation (eqA.trans eqB.symm)
    exact different (allocation_injective sameAllocation)

theorem Arena.sites_resolved (arena : Arena) (valid : arena.Valid)
    (site : GlobalObservationSite) (member : site∈arena.sites) :
    arena.globalLayout site.address=some site.physical := by
  obtain ⟨buffer,_,inside⟩:=List.mem_flatMap.mp member
  obtain ⟨delta,_,rfl⟩:=List.mem_map.mp inside
  exact arena.layout_buffer_byte valid buffer delta.val delta.isLt

theorem Arena.sites_global (arena : Arena) (site : GlobalObservationSite)
    (member : site∈arena.sites) : ∃ device,site.address.space=.global device := by
  obtain ⟨buffer,_,inside⟩:=List.mem_flatMap.mp member
  obtain ⟨delta,_,rfl⟩:=List.mem_map.mp inside
  exact ⟨arena.device,rfl⟩

theorem Arena.sites_cover (arena : Arena) (device : Nat) (offset : BitVec 64)
    (byte : PhysicalByte) (resolved : arena.globalLayout ⟨.global device,offset⟩=some byte) :
    byte∈arena.sites.map GlobalObservationSite.physical := by
  simp only [Arena.globalLayout] at resolved
  split at resolved
  · obtain ⟨buffer,low,high,eq⟩:=arena.locate_sound offset.toNat byte resolved
    have bound : offset.toNat-(arena.pointer buffer).toNat<arena.byteLength buffer := by omega
    let delta : Fin (arena.byteLength buffer):=⟨offset.toNat-(arena.pointer buffer).toNat,bound⟩
    exact List.mem_map.mpr ⟨arena.site buffer delta,arena.site_mem buffer delta,by simpa [Arena.site,delta] using eq.symm⟩
  · cases resolved

def Arena.observationDomain (arena : Arena) (valid : arena.Valid) :
    GlobalObservationDomain arena.globalLayout where
  sites:=arena.sites
  global:=arena.sites_global
  resolved:=arena.sites_resolved valid
  unique:=arena.sites_unique
  covers:=arena.sites_cover

#print axioms Arena.site_mem
#print axioms Arena.sites_unique
#print axioms Arena.sites_resolved
#print axioms Arena.sites_global
#print axioms Arena.sites_cover
end MoEPipeline
