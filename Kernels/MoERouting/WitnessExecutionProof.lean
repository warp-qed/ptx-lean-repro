import Kernels.MoERouting.ConstructiveRunProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def witnessAnswers (p : Params) (slot : ParameterSlot) : ParameterAnswer slot :=
  match slot with
  | ⟨0,_⟩=>⟨.bits 64 p.score0,⟨8,by decide,integerBytes 8 p.score0⟩,rfl,rfl,rfl⟩
  | ⟨1,_⟩=>⟨.bits 64 p.score1,⟨8,by decide,integerBytes 8 p.score1⟩,rfl,rfl,rfl⟩
  | ⟨2,_⟩=>⟨.bits 64 p.route,⟨8,by decide,integerBytes 8 p.route⟩,rfl,rfl,rfl⟩
  | ⟨3,_⟩=>⟨.bits 32 p.n,⟨4,by decide,integerBytes 4 p.n⟩,rfl,rfl,rfl⟩
  | ⟨n+4,h⟩=>False.elim (by omega)

noncomputable def witnessOracle (p : Params) (score0 score1 : Fin p.n.toNat → ℝ)
    (thread : ThreadCoord (geometry p)) : Oracle := fun query=>
  match query with
  | 0=>.scalar (.bits 64 p.score0)
  | 1=>.scalar (.bits 64 p.score1)
  | 2=>.scalar (.bits 64 p.route)
  | 3=>.scalar (.bits 32 p.n)
  | 4=>.scalar (.real .f32 (if hi : index p thread<p.n.toNat then score0 ⟨index p thread,hi⟩ else 0))
  | 5=>.scalar (.real .f32 (if hi : index p thread<p.n.toNat then score1 ⟨index p thread,hi⟩ else 0))
  | _=>.scalar (.bits 32 0)

noncomputable def witnessData (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (thread : ThreadCoord (geometry p)) : ThreadData :=
  ⟨witnessAnswers p,p.score0,p.score1,p.route,p.n,
    if hi : index p thread<p.n.toNat then
      .active (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)
        (bufferAccess p .score0 ⟨index p thread,hi⟩ (realBytes .f32 (score0 ⟨index p thread,hi⟩)) (pre.noWrap .score0))
        (bufferAccess p .score1 ⟨index p thread,hi⟩ (realBytes .f32 (score1 ⟨index p thread,hi⟩)) (pre.noWrap .score1))
        (bufferAccess p .route ⟨index p thread,hi⟩
          (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))
    else .inactive⟩

theorem witness_data_valid (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (thread : ThreadCoord (geometry p)) : (witnessData p initial score0 score1 pre thread).valid p thread := by
  have hword : (indexWord p thread).toNat=index p thread := index_word_no_wrap p thread pre.indexNoWrap
  by_cases hi : index p thread<p.n.toNat
  · simp only [witnessData,hi,↓reduceDIte,ThreadData.valid]
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
    · change decide (p.n.toNat≤(indexWord p thread).toNat)=false
      rw [hword]
      exact decide_eq_false (by omega)
    · simpa only [elementAddress,Params.pointer,hword,Nat.mul_comm] using
        buffer_access_valid p initial score0 score1 pre thread .score0 ⟨index p thread,hi⟩
          (realBytes .f32 (score0 ⟨index p thread,hi⟩))
    · simpa only [elementAddress,Params.pointer,hword,Nat.mul_comm] using
        buffer_access_valid p initial score0 score1 pre thread .score1 ⟨index p thread,hi⟩
          (realBytes .f32 (score1 ⟨index p thread,hi⟩))
    · have enc : encodeInteger .w32 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))=
          ⟨4,by decide,integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))⟩ := by rfl
      rw [enc]
      simpa only [elementAddress,Params.pointer,hword,Nat.mul_comm] using
        buffer_access_valid p initial score0 score1 pre thread .route ⟨index p thread,hi⟩
          (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)))
  · simp only [witnessData,hi,↓reduceDIte,ThreadData.valid]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change decide (p.n.toNat≤(indexWord p thread).toNat)=true
    rw [hword]
    exact decide_eq_true (by omega)

theorem witness_data_answers (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (thread : ThreadCoord (geometry p)) :
    (witnessData p initial score0 score1 pre thread).oracleAnswers (witnessOracle p score0 score1 thread) := by
  constructor
  · intro slot;fin_cases slot <;> rfl
  · by_cases hi : index p thread<p.n.toNat
    · simp [witnessData,hi,witnessOracle]
    · simp [witnessData,hi]

noncomputable def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) : ExecutionCandidate (kernel p profile initial) :=
  ⟨fun thread=>witnessOracle p score0 score1 thread,fun _=>20⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    (witnessExecution p profile initial score0 score1).Complete := by
  intro thread
  have final:=run_thread_data p profile thread (witnessOracle p score0 score1 thread)
    (witnessData p initial score0 score1 pre thread)
    (witness_data_valid p initial score0 score1 pre thread)
    (witness_data_answers p initial score0 score1 pre thread)
  change (runState p profile thread (witnessOracle p score0 score1 thread) 20).status=.exited
  rw [final]
  simp [ThreadData.final,witnessData,exitResult]
  split <;> rfl

#print axioms witness_data_valid
#print axioms witness_data_answers
#print axioms witness_execution_complete
end MoERouting
