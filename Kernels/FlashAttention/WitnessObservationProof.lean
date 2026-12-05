import Kernels.FlashAttention.WitnessLoopProof
namespace FlashAttention.Witness
open PTX.Model
abbrev ObservationPair (p : Params) := (buffer : Buffer) × Fin (4*p.elements buffer)

def observationSite (p : Params) (pair : ObservationPair p) : GlobalObservationSite :=
  ⟨⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer pair.1).toNat+pair.2.val)⟩,
    ⟨allocation pair.1,pair.2.val⟩⟩

def observationPairs (p : Params) : List (ObservationPair p) :=
  ([.q,.k,.v,.o] : List Buffer).flatMap fun buffer=>
    (List.finRange (4*p.elements buffer)).map fun i=>(⟨buffer,i⟩ : ObservationPair p)

def observationSites (p : Params) : List GlobalObservationSite :=
  (observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (4*p.elements buffer)) :
    (⟨buffer,i⟩ : ObservationPair p)∈observationPairs p := by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : ObservationPair p=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hb : xb=yb := by cases xb <;> cases yb <;> simp_all [observationSite,allocation]
  subst yb
  have hi : xi=yi:=Fin.ext ho
  subst yi;rfl

theorem observation_pairs_unique (p : Params) : (observationPairs p).Nodup := by
  change (observationPairs p).Pairwise (·≠·)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro buffer hbuffer
    exact (List.nodup_finRange (4*p.elements buffer)).map (by
      intro i j h
      cases h
      rfl)
  · apply List.Pairwise.imp _ (show ([Buffer.q,.k,.v,.o] : List Buffer).Pairwise (·≠·) by decide)
    intro first last hne x hx y hy heq
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hy
    exact hne (congrArg Sigma.fst heq)

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  simp only [observationSites,List.map_map]
  exact (observation_pairs_unique p).map (observation_physical_injective p)

theorem observation_sites_cover {initial : InitialMemory} (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory (initial:=initial) p).layout ⟨.global device,offset⟩=some physical) :
    physical∈(observationSites p).map GlobalObservationSite.physical := by
  simp only [memory] at h
  split at h
  · split at h
    · rename_i hmem
      have hi : offset.toNat-p.q.toNat<4*p.elements .q:=by omega
      let i : Fin (4*p.elements .q):=⟨offset.toNat-p.q.toNat,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p ⟨.q,i⟩,
        List.mem_map.mpr ⟨⟨.q,i⟩,observation_pair_mem p .q i,rfl⟩,rfl⟩
    · split at h
      · rename_i hmem
        have hi : offset.toNat-p.k.toNat<4*p.elements .k:=by omega
        let i : Fin (4*p.elements .k):=⟨offset.toNat-p.k.toNat,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p ⟨.k,i⟩,
          List.mem_map.mpr ⟨⟨.k,i⟩,observation_pair_mem p .k i,rfl⟩,rfl⟩
      · split at h
        · rename_i hmem
          have hi : offset.toNat-p.v.toNat<4*p.elements .v:=by omega
          let i : Fin (4*p.elements .v):=⟨offset.toNat-p.v.toNat,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p ⟨.v,i⟩,
            List.mem_map.mpr ⟨⟨.v,i⟩,observation_pair_mem p .v i,rfl⟩,rfl⟩
        · split at h
          · rename_i hmem
            have hi : offset.toNat-p.o.toNat<4*p.elements .o:=by omega
            let i : Fin (4*p.elements .o):=⟨offset.toNat-p.o.toNat,hi⟩
            cases h
            exact List.mem_map.mpr ⟨observationSite p ⟨.o,i⟩,
              List.mem_map.mpr ⟨⟨.o,i⟩,observation_pair_mem p .o i,rfl⟩,rfl⟩
          · cases h
  · cases h

def observationDomain (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) : GlobalObservationDomain (memory (initial:=initial) p).layout where
  sites:=observationSites p
  global:=by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_layout p initial q k v alpha pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover (initial:=initial) p

noncomputable def resultMemory (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if hi : byte.offset<4*(p.m.toNat*p.d.toNat) then
      matrixByte p.m.toNat p.d.toNat (attention p q k v alpha) ⟨byte.offset,hi⟩
    else initial byte
  else initial byte

noncomputable def observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) : ObservedExecution (kernel p profile initial) :=
  ⟨execution p profile initial q k v alpha,observationDomain p initial q k v alpha pre,
    resultMemory p initial q k v alpha⟩

#print axioms observation_pair_mem
#print axioms observation_physical_injective
#print axioms observation_pairs_unique
#print axioms observation_sites_unique
#print axioms observation_sites_cover
end FlashAttention.Witness
