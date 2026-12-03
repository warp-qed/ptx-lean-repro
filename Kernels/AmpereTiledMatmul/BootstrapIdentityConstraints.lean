import Kernels.AmpereTiledMatmul.BootstrapOriginUniqueness
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem execution_origin_unique (profile : MachineProfile) (x y : Nat) (origin : EventOrigin)
    (hx : ((graph profile).event? x).bind executionOrigin=some origin)
    (hy : ((graph profile).event? y).bind executionOrigin=some origin) : x=y := by
  have pairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun p q : EventOrigin=>p≠q)
      ((graph profile).events.filterMap executionOrigin) from graph_execution_origins_unique profile)
  cases hxe : (graph profile).event? x with
  | none=>simp only [hxe,Option.bind_none,reduceCtorEq] at hx
  | some ex=>
    cases hye : (graph profile).event? y with
    | none=>simp only [hye,Option.bind_none,reduceCtorEq] at hy
    | some ey=>
      simp only [hxe,Option.bind_some] at hx
      simp only [hye,Option.bind_some] at hy
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hxe
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hye
      by_contra different
      rcases Nat.lt_or_gt_of_ne different with lt | gt
      · have bad:=pairs.rel_getElem_of_lt hxb hyb lt
        rw [hxval,hyval] at bad
        exact bad origin hx origin hy rfl
      · have bad:=pairs.rel_getElem_of_lt hyb hxb gt
        rw [hyval,hxval] at bad
        exact bad origin hy origin hx rfl

theorem program_point_origin (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (hp : (graph profile).programPoint id=some point) :
    ((graph profile).event? id).bind executionOrigin=some (.program point) := by
  cases he : (graph profile).event? id with
  | none=>simp only [ExecutionGraph.programPoint,he,Option.bind_none,reduceCtorEq] at hp
  | some event=>
    have ho : event.origin.programPoint=some point := by
      simpa only [ExecutionGraph.programPoint,he,Option.bind_some,Event.programPoint] using hp
    cases origin : event.origin <;>
      simp only [EventOrigin.programPoint,origin,reduceCtorEq] at ho
    cases ho
    simp only [he,Option.bind_some,executionOrigin,origin]

theorem graph_program_points (profile : MachineProfile) : (graph profile).uniqueProgramPoints := by
  intro x y point hx hy
  exact execution_origin_unique profile x y (.program point)
    (program_point_origin profile x point hx) (program_point_origin profile y point hy)

theorem graph_async_origins (profile : MachineProfile) : (graph profile).uniqueAsyncOrigins := by
  intro x y first last issuer clock agent slot hx hy hfirst hlast
  apply execution_origin_unique profile x y (.asynchronous issuer clock agent slot)
  · simp only [hx,Option.bind_some,executionOrigin,hfirst]
  · simp only [hy,Option.bind_some,executionOrigin,hlast]

#print axioms execution_origin_unique
#print axioms program_point_origin
#print axioms graph_program_points
#print axioms graph_async_origins
end AmpereTiledMatmul.ParameterDependencyForward
