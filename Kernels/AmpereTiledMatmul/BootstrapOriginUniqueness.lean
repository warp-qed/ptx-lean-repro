import Kernels.AmpereTiledMatmul.BootstrapMemoryAxioms
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

inductive LocalOrigin where
  | program (clock slot phase : Nat)
  | asynchronous (clock agent slot : Nat)
  deriving DecidableEq

def buildOrigin (t : ThreadId) : LocalOrigin → EventOrigin
  | .program clock slot phase=>.program ⟨t,clock,slot,phase⟩
  | .asynchronous clock agent slot=>.asynchronous t clock agent slot

def localActiveOrigins : List LocalOrigin :=
  [.program 78 0 0,.asynchronous 78 0 0,.asynchronous 78 0 1,
   .program 79 0 0,.asynchronous 79 0 0,.asynchronous 79 0 1,
   .program 80 0 0,.program 81 0 0,.program 82 0 0,.program 82 1 1,
   .program 83 0 0,.program 83 1 1,.program 83 2 2,.program 83 3 3,
   .program 83 4 4,.program 83 5 5,.program 83 6 6,.program 83 7 7,.program 83 8 8,
   .program 84 0 0,.program 84 1 1,.program 84 2 2,.program 84 3 3,.program 84 4 4,
   .program 85 0 0,.program 86 0 0,.program 86 1 1]

def localOrigins (cta : Fin 2) : List LocalOrigin :=
  [.program 0 0 0,.program 1 0 0,.program 2 0 0,.program 3 0 0,
   .program 4 0 0,.program 5 0 0,.program 6 0 0]++
  (if cta.val=0 then [] else localActiveOrigins)++
  [.program (storeStart cta) 0 0,.program (storeStart cta+1) 0 0,
   .program (storeStart cta+2) 0 0,.program (storeStart cta+3) 0 0,
   .program (storeStart cta+4) 0 0]

def executionOrigin (event : Event SymbolicByte) : Option EventOrigin :=
  match event.origin with
  | .program point=>some (.program point)
  | .asynchronous issuer clock agent slot=>some (.asynchronous issuer clock agent slot)
  | _=>none

theorem thread_execution_origins (cta : Fin 2) (lane : Fin 32) :
    (threadSequence cta lane).filterMap executionOrigin=
      (localOrigins cta).map (buildOrigin ((geometry params).threadId (thread cta lane))) := by
  fin_cases cta <;> rfl

theorem local_origins_unique (cta : Fin 2) : (localOrigins cta).Nodup := by
  fin_cases cta <;> decide

theorem build_origin_injective (t : ThreadId) : Function.Injective (buildOrigin t) := by
  intro x y h
  cases x <;> cases y <;> simp_all [buildOrigin,ProgramPoint.mk.injEq]

theorem build_origin_participant (t : ThreadId) (key : LocalOrigin) :
    (buildOrigin t key).participant=.gpuThread t := by cases key <;> rfl

abbrev ThreadPair := Fin 2 × Fin 32
def threadPairs : List ThreadPair := (List.finRange 2).product (List.finRange 32)
def pairThread (pair : ThreadPair) : ThreadId :=
  (geometry params).threadId (thread pair.1 pair.2)
def pairOrigins (pair : ThreadPair) : List EventOrigin :=
  (localOrigins pair.1).map (buildOrigin (pairThread pair))

theorem thread_pairs_unique : threadPairs.Nodup :=
  (List.nodup_finRange 2).product (List.nodup_finRange 32)

theorem pair_thread_injective : Function.Injective pairThread := by
  intro x y h
  have ht:=(geometry params).threadId_injective h
  apply Prod.ext
  · exact congrArg (fun t : ThreadCoord (geometry params)=>t.block.x) ht
  · exact congrArg (fun t : ThreadCoord (geometry params)=>t.localThread.x) ht

theorem pair_origins_unique (pair : ThreadPair) : (pairOrigins pair).Nodup :=
  (local_origins_unique pair.1).map (build_origin_injective (pairThread pair))

theorem pair_origins_disjoint (first last : ThreadPair) (different : first≠last)
    (x : EventOrigin) (hx : x∈pairOrigins first) (y : EventOrigin) (hy : y∈pairOrigins last) :
    x≠y := by
  obtain ⟨kx,_,rfl⟩:=List.mem_map.mp hx
  obtain ⟨ky,_,rfl⟩:=List.mem_map.mp hy
  intro eq
  have participant:=congrArg EventOrigin.participant eq
  rw [build_origin_participant,build_origin_participant] at participant
  exact different (pair_thread_injective (Participant.gpuThread.inj participant))

theorem all_origins_unique : (threadPairs.flatMap pairOrigins).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro pair member
    exact pair_origins_unique pair
  · apply List.Pairwise.imp _ thread_pairs_unique
    intro first last different
    exact pair_origins_disjoint first last different

theorem observer_no_execution_origins (profile : MachineProfile) :
    (observed profile).observerEvents.filterMap executionOrigin=[] := by
  simp [ObservedExecution.observerEvents,List.filterMap_map,Function.comp_def,
    observerEvent,executionOrigin]

theorem graph_execution_origins (profile : MachineProfile) :
    (graph profile).events.filterMap executionOrigin=threadPairs.flatMap pairOrigins := by
  have root : ([⟨.boundary params.launch,.boundary .kernelStart⟩] : List (Event SymbolicByte)).filterMap
      executionOrigin=[] := rfl
  have finish : ([⟨.boundary params.launch,.boundary .kernelEnd⟩] : List (Event SymbolicByte)).filterMap
      executionOrigin=[] := rfl
  rw [graph_events]
  simp only [List.filterMap_append]
  rw [root,finish,observer_no_execution_origins]
  simp only [List.nil_append,List.append_nil,List.filterMap_flatMap,thread_execution_origins,
    threadPairs,pairOrigins,pairThread,List.product,List.flatMap_assoc,List.flatMap_map]

theorem graph_execution_origins_unique (profile : MachineProfile) :
    ((graph profile).events.filterMap executionOrigin).Nodup := by
  rw [graph_execution_origins]
  exact all_origins_unique

#print axioms thread_execution_origins
#print axioms local_origins_unique
#print axioms build_origin_injective
#print axioms build_origin_participant
#print axioms thread_pairs_unique
#print axioms pair_thread_injective
#print axioms pair_origins_unique
#print axioms pair_origins_disjoint
#print axioms all_origins_unique
#print axioms observer_no_execution_origins
#print axioms graph_execution_origins
#print axioms graph_execution_origins_unique
end AmpereTiledMatmul.ParameterDependencyForward
