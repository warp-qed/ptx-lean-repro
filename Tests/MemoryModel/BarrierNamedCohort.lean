import Common.PTX.MemoryModel.Protocols.Barrier

namespace PTX.Model.Tests.BarrierNamedCohort
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- These fixtures check a fixed barrier generation in a concrete protocol
graph. They are not complete interpreter candidates or hardware executions. -/
def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨64,1,1⟩,⟨1,1,1⟩⟩

def coord (t : Fin 64) : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨t,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩

def tid (t : Fin 64) : ThreadId := geometry.threadId (coord t)

theorem tid_injective : Function.Injective tid := by
  intro a b same
  exact congrArg (fun c : ThreadCoord geometry=>c.localThread.x)
    (geometry.threadId_injective same)

def use32 : BarrierUse := ⟨0,some 32,false⟩
def use64 : BarrierUse := ⟨0,some 64,false⟩
def first : ProgramPoint := ⟨tid 0,1,0,0⟩
def returned : ProgramPoint := ⟨tid 0,1,1,1⟩
def returning : Event SymbolicByte := ⟨.program returned,.barrierReturn use32⟩
def matching : BarrierMatching := ⟨fun _=>0⟩

def protocolGraph (events : List (Event SymbolicByte)) : ExecutionGraph SymbolicByte :=
  {events:=events,layout:=fun _=>none,initial:=fun _=>.bits 0,
   rf:=fun _ _ _=>False,co:=fun _ _ _=>False,sc:=fun _ _=>False}

def second : ProgramPoint := ⟨tid 32,1,0,0⟩
def mismatchGraph : ExecutionGraph SymbolicByte := protocolGraph
  [⟨.program first,.barrierArrive use32⟩,
   ⟨.program second,.barrierArrive use64⟩,returning]

/-- Two in-range,warp-multiple counts cannot describe the SAME active
generation. This does not reject their use in separate generations. -/
theorem same_generation_count_mismatch_rejected :
    ¬mismatchGraph.FullCTABarrierRules geometry matching := by
  intro rules
  obtain ⟨_,_,_,_,cohort,_⟩:=rules.namedCountReady 2 returned use32 32 rfl rfl
  have different:=(cohort 1 second use64 rfl rfl rfl rfl).1
  change 64=32 at different
  omega

def sparseThread (i : Fin 32) : ThreadId :=
  if i.val=0 then tid 0 else tid ⟨31+i.val,by omega⟩

def sparsePoint (i : Fin 32) : ProgramPoint := ⟨sparseThread i,1,0,0⟩
def sparseArrival (i : Fin 32) : Event SymbolicByte :=
  ⟨.program (sparsePoint i),.barrierArrive use32⟩
def sparseEvents : List (Event SymbolicByte) := List.ofFn sparseArrival++[returning]
def sparseGraph : ExecutionGraph SymbolicByte := protocolGraph sparseEvents

theorem sparseThread_ne_one (i : Fin 32) : sparseThread i≠tid 1 := by
  unfold sparseThread
  split
  · intro same
    have ranks:=congrArg Fin.val (tid_injective same)
    change 0=1 at ranks
    omega
  · intro same
    have ranks:=congrArg Fin.val (tid_injective same)
    change 31+i.val=1 at ranks
    omega

theorem sparse_arrival_owner (id : Nat) (point : ProgramPoint) (actual : BarrierUse)
    (found : sparseGraph.barrierArrival? id=some (point,actual)) :
    ∃ i : Fin 32,point.thread=sparseThread i := by
  obtain ⟨event,here,origin,kind⟩:=sparseGraph.arrival_info id point actual found
  have member : event∈sparseEvents:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  rcases List.mem_append.mp member with inside | inside
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp inside
    have points : sparsePoint i=point:=by injection origin
    exact ⟨i,(congrArg ProgramPoint.thread points).symm⟩
  · have same:=List.mem_singleton.mp inside
    subst event
    cases kind

theorem sparse_no_arrival_one :
    ¬∃ a,sparseGraph.arrivalOf matching (tid 1) 0 0 a := by
  rintro ⟨a,point,actual,found,owner,_,_⟩
  obtain ⟨i,same⟩:=sparse_arrival_owner a point actual found
  exact sparseThread_ne_one i (same.symm.trans owner)

theorem sparse_no_exit (thread : ThreadId) :
    ¬sparseGraph.exitedBeforeGeneration matching thread 0 0 := by
  rintro ⟨⟨id,event,_,here,_,_,kind⟩,_⟩
  have member : event∈sparseEvents:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  rcases List.mem_append.mp member with inside | inside
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp inside
    cases kind
  · have same:=List.mem_singleton.mp inside
    subst event
    cases kind

/-- Thirty-two arrivals spread across two incomplete warps do not release
thread0 while its launched,non-exited warp peer1 has not arrived. -/
theorem missing_own_warp_lane_rejected :
    ¬sparseGraph.FullCTABarrierRules geometry matching := by
  intro rules
  have returnedHere : sparseGraph.barrierReturn? 32=some (returned,use32):=by rfl
  obtain ⟨_,_,_,_,_,warp⟩:=rules.namedCountReady 32 returned use32 32 returnedHere rfl
  rcases warp (tid 1) (geometry.threadId_mem (coord 1)) rfl rfl with arrival | exited
  · exact sparse_no_arrival_one arrival
  · exact sparse_no_exit (tid 1) exited

def overfullThread (i : Fin 33) : ThreadId := tid ⟨i.val,by omega⟩
def overfullPoint (i : Fin 33) : ProgramPoint := ⟨overfullThread i,1,0,0⟩
def overfullArrival (i : Fin 33) : Event SymbolicByte :=
  ⟨.program (overfullPoint i),.barrierArrive use32⟩
def overfullGraph : ExecutionGraph SymbolicByte := protocolGraph
  (List.ofFn overfullArrival++[returning])

/-- One32-participant generation cannot contain33 distinct actual arrivals.
The returner's own warp has all32 arrivals;that guard alone is insufficient. -/
theorem same_generation_capacity_rejected :
    ¬overfullGraph.FullCTABarrierRules geometry matching := by
  intro rules
  have returnedHere : overfullGraph.barrierReturn? 33=some (returned,use32):=by rfl
  obtain ⟨threads,_distinct,length,_,cohort,_⟩:=
    rules.namedCountReady 33 returned use32 32 returnedHere rfl
  have subset : List.ofFn overfullThread⊆threads := by
    intro thread member
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp member
    have inside : overfullArrival i∈overfullGraph.events:=
      List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp inside
    have record : overfullGraph.event? id=some (overfullArrival i):=here
    have arrived : overfullGraph.barrierArrival? id=some (overfullPoint i,use32):=by
      simp only [ExecutionGraph.barrierArrival?,record,Option.bind_some]
      rfl
    exact (cohort id (overfullPoint i) use32 arrived rfl rfl rfl).2
  have unique : (List.ofFn overfullThread).Nodup:=by decide
  have bound:=(unique.subperm subset).length_le
  simp only [List.length_ofFn] at bound
  omega

#print axioms same_generation_count_mismatch_rejected
#print axioms missing_own_warp_lane_rejected
#print axioms same_generation_capacity_rejected
end PTX.Model.Tests.BarrierNamedCohort
