import Common.Proof
import Kernels.AmpereTiledMatmul.DirectParameterProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def bufferAllocation : Buffer → Nat
  | .a=>0 | .b=>1 | .c=>2

theorem pre_buffer_layout (p : Params) (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (buffer : Buffer)
    (delta : Nat) (hdelta : delta<buffer.bytes*p.elements buffer) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨bufferAllocation buffer,delta⟩ := by
  have hn:=pre.noWrap buffer
  have hmod : ((p.pointer buffer).toNat+delta)%18446744073709551616=(p.pointer buffer).toNat+delta :=
    Nat.mod_eq_of_lt (by omega)
  have hmem : (p.pointer buffer).toNat≤(p.pointer buffer).toNat+delta ∧
      (p.pointer buffer).toNat+delta<(p.pointer buffer).toNat+buffer.bytes*p.elements buffer := by omega
  have separate (other : Buffer) (hne : other≠buffer) :
      ¬((p.pointer other).toNat≤(p.pointer buffer).toNat+delta ∧
        (p.pointer buffer).toNat+delta<(p.pointer other).toNat+other.bytes*p.elements other) := by
    have hh:=pre.disjoint other buffer hne
    rcases hh with hz | hz | hleft | hright
    · rw [hz,Nat.mul_zero,Nat.add_zero]
      omega
    · rw [hz,Nat.mul_zero] at hdelta
      omega
    · omega
    · omega
  cases buffer with
  | a=>
    simp only [Params.pointer,Params.elements,Buffer.bytes] at hmod hmem
    simp [memory,Params.pointer,Params.elements,bufferAllocation,Buffer.bytes,BitVec.toNat_ofNat,hmod,hmem]
  | b=>
    have hnotA:=separate .a (by decide)
    simp only [Params.pointer,Params.elements,Buffer.bytes] at hmod hmem hnotA
    simp [memory,Params.pointer,Params.elements,bufferAllocation,Buffer.bytes,BitVec.toNat_ofNat,hmod,hmem,hnotA]
  | c=>
    have hnotA:=separate .a (by decide)
    have hnotB:=separate .b (by decide)
    simp only [Params.pointer,Params.elements,Buffer.bytes] at hmod hmem hnotA hnotB
    simp [memory,Params.pointer,Params.elements,bufferAllocation,Buffer.bytes,BitVec.toNat_ofNat,hmod,hmem,hnotA,hnotB]

abbrev ObservationPair (p : Params) := (buffer : Buffer) × Fin (buffer.bytes*p.elements buffer)

def observationSite (p : Params) (pair : ObservationPair p) : GlobalObservationSite :=
  ⟨⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer pair.1).toNat+pair.2.val)⟩,
    ⟨bufferAllocation pair.1,pair.2.val⟩⟩

def observationPairs (p : Params) : List (ObservationPair p) :=
  ([.a,.b,.c] : List Buffer).flatMap fun buffer=>
    (List.finRange (buffer.bytes*p.elements buffer)).map fun i=>(⟨buffer,i⟩ : ObservationPair p)

def observationSites (p : Params) : List GlobalObservationSite :=
  (observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (buffer.bytes*p.elements buffer)) :
    (⟨buffer,i⟩ : ObservationPair p)∈observationPairs p := by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : ObservationPair p=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hb : xb=yb := by cases xb <;> cases yb <;> simp_all [observationSite,bufferAllocation]
  subst yb
  have hi : xi=yi:=Fin.ext ho
  subst yi;rfl

theorem observation_pairs_unique (p : Params) : (observationPairs p).Nodup := by
  change (observationPairs p).Pairwise (·≠·)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro buffer hbuffer
    exact (List.nodup_finRange (buffer.bytes*p.elements buffer)).map (by
      intro i j h
      cases h
      rfl)
  · apply List.Pairwise.imp _ (show ([Buffer.a,.b,.c] : List Buffer).Pairwise (·≠·) by decide)
    intro first last hne x hx y hy heq
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hy
    exact hne (congrArg Sigma.fst heq)

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  simp only [observationSites,List.map_map]
  exact (observation_pairs_unique p).map (observation_physical_injective p)

theorem observation_sites_cover (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory p).layout ⟨.global device,offset⟩=some physical) :
    physical∈(observationSites p).map GlobalObservationSite.physical := by
  simp only [memory] at h
  split at h
  · split at h
    · rename_i hmem
      have hi : offset.toNat-p.a.toNat<2*p.elements .a:=by omega
      let i : Fin (2*p.elements .a):=⟨offset.toNat-p.a.toNat,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p ⟨.a,i⟩,
        List.mem_map.mpr ⟨⟨.a,i⟩,observation_pair_mem p .a i,rfl⟩,rfl⟩
    · split at h
      · rename_i hmem
        have hi : offset.toNat-p.b.toNat<2*p.elements .b:=by omega
        let i : Fin (2*p.elements .b):=⟨offset.toNat-p.b.toNat,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p ⟨.b,i⟩,
          List.mem_map.mpr ⟨⟨.b,i⟩,observation_pair_mem p .b i,rfl⟩,rfl⟩
      · split at h
        · rename_i hmem
          have hi : offset.toNat-p.c.toNat<4*p.elements .c:=by omega
          let i : Fin (4*p.elements .c):=⟨offset.toNat-p.c.toNat,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p ⟨.c,i⟩,
            List.mem_map.mpr ⟨⟨.c,i⟩,observation_pair_mem p .c i,rfl⟩,rfl⟩
        · cases h
  · cases h

def observationDomain (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) : GlobalObservationDomain (memory p).layout where
  sites:=observationSites p
  global:=by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_layout p initial a b pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover p

#print axioms pre_buffer_layout
#print axioms observation_pair_mem
#print axioms observation_physical_injective
#print axioms observation_pairs_unique
#print axioms observation_sites_unique
#print axioms observation_sites_cover
end AmpereTiledMatmul
