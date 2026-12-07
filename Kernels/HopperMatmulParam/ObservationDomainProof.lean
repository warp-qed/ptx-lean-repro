import Kernels.HopperMatmulParam.InputByteLayoutProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
abbrev ObservationPair (p : Params) := (buffer : Buffer) × Fin (p.byteLength buffer)

def observationSite (p : Params) (pair : ObservationPair p) : GlobalObservationSite :=
  ⟨⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer pair.1).toNat+pair.2.val)⟩,
    ⟨Buffer.allocation pair.1,pair.2.val⟩⟩

def observationPairs (p : Params) : List (ObservationPair p) :=
  ([.a,.b,.c,.arguments] : List Buffer).flatMap fun buffer=>
    (List.finRange (p.byteLength buffer)).map fun i=>(⟨buffer,i⟩ : ObservationPair p)

def observationSites (p : Params) : List GlobalObservationSite :=
  (observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (p.byteLength buffer)) :
    (⟨buffer,i⟩ : ObservationPair p)∈observationPairs p := by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : ObservationPair p=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hb : xb=yb := by cases xb <;> cases yb <;> simp_all [observationSite,Buffer.allocation]
  subst yb
  have hi : xi=yi:=Fin.ext ho
  subst yi;rfl

theorem observation_pairs_unique (p : Params) : (observationPairs p).Nodup := by
  change (observationPairs p).Pairwise (·≠·)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro buffer hbuffer
    exact (List.nodup_finRange (p.byteLength buffer)).map (by
      intro i j h
      cases h
      rfl)
  · apply List.Pairwise.imp _ (show ([Buffer.a,.b,.c,.arguments] : List Buffer).Pairwise (·≠·) by decide)
    intro first last hne x hx y hy heq
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hy
    exact hne (congrArg Sigma.fst heq)

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  simp only [observationSites,List.map_map]
  exact (observation_pairs_unique p).map (observation_physical_injective p)


theorem observation_sites_cover (p : Params) (initial : InitialMemory)
    (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory p initial).layout ⟨.global device,offset⟩=some physical) :
    physical∈(observationSites p).map GlobalObservationSite.physical := by
  simp only [memory] at h
  split at h
  · split at h
    · rename_i hmem
      simp only [Params.byteLength] at hmem
      have hi : offset.toNat-p.a.toNat<p.byteLength .a := by
        change offset.toNat-p.a.toNat<2*(64*inner p)
        omega
      let i : Fin (p.byteLength .a):=⟨offset.toNat-p.a.toNat,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p ⟨.a,i⟩,
        List.mem_map.mpr ⟨⟨.a,i⟩,observation_pair_mem p .a i,rfl⟩,rfl⟩
    · split at h
      · rename_i hmem
        simp only [Params.byteLength] at hmem
        have hi : offset.toNat-p.b.toNat<p.byteLength .b := by
          change offset.toNat-p.b.toNat<2*(inner p*8)
          omega
        let i : Fin (p.byteLength .b):=⟨offset.toNat-p.b.toNat,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p ⟨.b,i⟩,
          List.mem_map.mpr ⟨⟨.b,i⟩,observation_pair_mem p .b i,rfl⟩,rfl⟩
      · split at h
        · rename_i hmem
          simp only [Params.byteLength] at hmem
          have hi : offset.toNat-p.c.toNat<p.byteLength .c := by
            change offset.toNat-p.c.toNat<2048
            omega
          let i : Fin (p.byteLength .c):=⟨offset.toNat-p.c.toNat,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p ⟨.c,i⟩,
            List.mem_map.mpr ⟨⟨.c,i⟩,observation_pair_mem p .c i,rfl⟩,rfl⟩
        · split at h
          · rename_i hmem
            change p.parameterWindow.base.toNat≤offset.toNat ∧ offset.toNat<p.parameterWindow.base.toNat+p.parameterWindow.size at hmem
            have hi : offset.toNat-p.parameterWindow.base.toNat<p.byteLength .arguments := by
              change offset.toNat-p.parameterWindow.base.toNat<p.parameterWindow.size
              omega
            let i : Fin (p.byteLength .arguments):=⟨offset.toNat-p.parameterWindow.base.toNat,hi⟩
            cases h
            exact List.mem_map.mpr ⟨observationSite p ⟨.arguments,i⟩,
              List.mem_map.mpr ⟨⟨.arguments,i⟩,observation_pair_mem p .arguments i,rfl⟩,rfl⟩
          · cases h
  · cases h

def observationDomain (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) : GlobalObservationDomain (memory p initial).layout where
  sites:=observationSites p
  global:=by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_byte_layout_nat p initial a b pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover p initial

#print axioms observation_sites_unique
#print axioms observation_sites_cover
end HopperMatmulParam.Witness
