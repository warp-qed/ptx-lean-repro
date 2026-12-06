import Kernels.HopperMatmul.GlobalBufferLayoutProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- One real global byte per physical buffer byte. This is the original
observer-domain obligation, used here only to close the existing core-model
diagnostic, not an additional asynchronous execution family. -/
abbrev ObservationPair (p : Params) := (buffer : Buffer) × Fin (p.byteLength buffer)

def observationSite (p : Params) (pair : ObservationPair p) : GlobalObservationSite:=
  ⟨⟨.global p.launch.device,p.pointer pair.1+BitVec.ofNat 64 pair.2.val⟩,
    ⟨pair.1.allocation,pair.2.val⟩⟩

def observationPairs (p : Params) : List (ObservationPair p):=
  ([.a,.b,.c,.mapA,.mapB]:List Buffer).flatMap fun buffer=>
    (List.finRange (p.byteLength buffer)).map fun i=>(⟨buffer,i⟩:ObservationPair p)

def observationSites (p : Params) : List GlobalObservationSite:=(observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (p.byteLength buffer)) :
    (⟨buffer,i⟩:ObservationPair p)∈observationPairs p:=by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : ObservationPair p=>(observationSite p pair).physical):=by
  intro first last equal
  have allocation:=congrArg PhysicalByte.allocation equal
  have offset:=congrArg PhysicalByte.offset equal
  rcases first with ⟨firstBuffer,firstOffset⟩
  rcases last with ⟨lastBuffer,lastOffset⟩
  have buffers : firstBuffer=lastBuffer:=by
    cases firstBuffer <;> cases lastBuffer <;> simp_all [observationSite,Buffer.allocation]
  subst lastBuffer
  have offsets : firstOffset=lastOffset:=Fin.ext offset
  subst lastOffset;rfl

theorem observation_pairs_unique (p : Params) : (observationPairs p).Nodup:=by
  change (observationPairs p).Pairwise (·≠·)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro buffer member
    exact (List.nodup_finRange (p.byteLength buffer)).map (by
      intro first last equal
      cases equal
      rfl)
  · apply List.Pairwise.imp _ (show ([Buffer.a,.b,.c,.mapA,.mapB]:List Buffer).Pairwise (·≠·) by decide)
    intro first last different left leftHere right rightHere equal
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp leftHere
    obtain ⟨j,here,rfl⟩:=List.mem_map.mp rightHere
    exact different (congrArg Sigma.fst equal)

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup:=by
  simp only [observationSites,List.map_map]
  exact (observation_pairs_unique p).map (observation_physical_injective p)

theorem observation_sites_cover (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (found : (memory p).layout ⟨.global device,offset⟩=some physical) :
    physical∈(observationSites p).map GlobalObservationSite.physical:=by
  simp only [memory] at found
  split at found
  · split at found
    · rename_i hit
      have inside : offset.toNat-p.a.toNat<p.byteLength .a:=by
        omega
      let i : Fin (p.byteLength .a):=⟨offset.toNat-p.a.toNat,inside⟩
      cases found
      exact List.mem_map.mpr ⟨observationSite p ⟨.a,i⟩,
        List.mem_map.mpr ⟨⟨.a,i⟩,observation_pair_mem p .a i,rfl⟩,rfl⟩
    · split at found
      · rename_i hit
        have inside : offset.toNat-p.b.toNat<p.byteLength .b:=by
          omega
        let i : Fin (p.byteLength .b):=⟨offset.toNat-p.b.toNat,inside⟩
        cases found
        exact List.mem_map.mpr ⟨observationSite p ⟨.b,i⟩,
          List.mem_map.mpr ⟨⟨.b,i⟩,observation_pair_mem p .b i,rfl⟩,rfl⟩
      · split at found
        · rename_i hit
          have inside : offset.toNat-p.c.toNat<p.byteLength .c:=by
            omega
          let i : Fin (p.byteLength .c):=⟨offset.toNat-p.c.toNat,inside⟩
          cases found
          exact List.mem_map.mpr ⟨observationSite p ⟨.c,i⟩,
            List.mem_map.mpr ⟨⟨.c,i⟩,observation_pair_mem p .c i,rfl⟩,rfl⟩
        · split at found
          · rename_i hit
            have inside : offset.toNat-p.mapA.toNat<p.byteLength .mapA:=by
              change _<128
              omega
            let i : Fin (p.byteLength .mapA):=⟨offset.toNat-p.mapA.toNat,inside⟩
            cases found
            exact List.mem_map.mpr ⟨observationSite p ⟨.mapA,i⟩,
              List.mem_map.mpr ⟨⟨.mapA,i⟩,observation_pair_mem p .mapA i,rfl⟩,rfl⟩
          · split at found
            · rename_i hit
              have inside : offset.toNat-p.mapB.toNat<p.byteLength .mapB:=by
                change _<128
                omega
              let i : Fin (p.byteLength .mapB):=⟨offset.toNat-p.mapB.toNat,inside⟩
              cases found
              exact List.mem_map.mpr ⟨observationSite p ⟨.mapB,i⟩,
                List.mem_map.mpr ⟨⟨.mapB,i⟩,observation_pair_mem p .mapB i,rfl⟩,rfl⟩
            · cases found
  · cases found

def observationDomain (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    GlobalObservationDomain (memory p).layout where
  sites:=observationSites p
  global:=by
    intro site member
    obtain ⟨pair,here,rfl⟩:=List.mem_map.mp member
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site member
    obtain ⟨⟨buffer,i⟩,here,rfl⟩:=List.mem_map.mp member
    exact pre_buffer_byte_layout p initial a b pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover p
#print axioms observation_pair_mem
#print axioms observation_physical_injective
#print axioms observation_pairs_unique
#print axioms observation_sites_unique
#print axioms observation_sites_cover
end HopperMatmul
