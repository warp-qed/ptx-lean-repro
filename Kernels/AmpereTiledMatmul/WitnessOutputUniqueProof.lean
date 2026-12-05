import Kernels.AmpereTiledMatmul.WitnessOutputCoverageProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A C byte has one actual store identity, derived from the real writer
inventory and original output owner map. No consistency premise is used. -/
theorem actual_C_write_unique (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (i : Fin 4) (w : ConsistencyWitness) (current other : Nat)
    (byte : PhysicalByte) (value otherValue : SymbolicByte)
    (currentHere : (w.graph (observed p profile c.initial c.a c.b c.pre)).event? current=some
      ⟨.program ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
          none,some (outputAccess p c (finalAccumulator p c) i)⟩⟩)
    (currentWrite : (w.graph (observed p profile c.initial c.a c.b c.pre)).toByteGraph.writes current byte value)
    (otherWrite : (w.graph (observed p profile c.initial c.a c.b c.pre)).toByteGraph.writes other byte otherValue)
    (output : byte.allocation=2) : other=current := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  change g.event? current=some _ at currentHere
  have currentMemory : g.memory? current=some
      ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
        none,some (outputAccess p c (finalAccumulator p c) i)⟩:=by
    simp [ExecutionGraph.memory?,currentHere,Event.memory?]
  have currentPhysical:=weak_store_byte_physical g current ((geometry p).threadId c.thread)
    (outputAccess p c (finalAccumulator p c) i) currentMemory byte value currentWrite
  obtain ⟨thread,active,event,access,here,classified,physical⟩:=
    graph_positive_written_byte p profile c.initial c.a c.b c.pre w other byte otherValue otherWrite
  rcases classified with ⟨slice,isB,copy⟩|⟨j,eventEq,accessEq⟩
  · have allocation:=positive_copy_physical_allocation p ⟨c.initial,c.a,c.b,c.pre,thread,active⟩
      slice isB event access copy byte otherValue physical
    omega
  · rw [accessEq] at physical
    obtain ⟨sameThread,sameIndex⟩:=output_same_byte_owner p c.initial c.a c.b c.pre
      c.thread thread c.active active i j byte value otherValue currentPhysical physical
    subst thread
    subst j
    have origin : event.origin=.program
        ⟨(geometry p).threadId c.thread,92+15*(p.k.toNat/16)+i.val,0,0⟩:=by rw [eventEq]
    have firstPoint:=program_point_of_origin g current _ _ currentHere rfl
    have otherPoint:=program_point_of_origin g other event _ here origin
    have unique : g.uniqueProgramPoints:=
      observed_program_points p profile c.initial c.a c.b c.pre w.rf w.co w.sc
    exact unique other current _ otherPoint firstPoint

#print axioms actual_C_write_unique
end AmpereTiledMatmul.Witness
