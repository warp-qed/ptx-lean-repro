import Common.PTX.MemoryModel.Protocols.LdMatrixProtocol
import Common.PTX.MemoryModel.Protocols.MmaProtocol

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

def mmaEventRecord? (event : Event Byte) : Option (ProgramPoint × Mma16816Record) :=
  match event.origin,event.kind with
      | .program point,.mma16816 record=>some (point,record)
      | _,_=>none

def ldMatrixEventRecord? (event : Event Byte) : Option (ProgramPoint × LdMatrixRecord) :=
  match event.origin,event.kind with
      | .program point,.ldMatrix record=>some (point,record)
      | _,_=>none

theorem mma_lookup_as_bind (graph : ExecutionGraph Byte) (id : Nat) :
    graph.mma16816? id=(graph.event? id).bind mmaEventRecord? := by
  cases found : graph.event? id with
  | none=>simp [mma16816?,found]
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp [mma16816?,found,origin,kind,mmaEventRecord?]

theorem ld_matrix_lookup_as_bind (graph : ExecutionGraph Byte) (id : Nat) :
    graph.ldMatrix? id=(graph.event? id).bind ldMatrixEventRecord? := by
  cases found : graph.event? id with
  | none=>simp [ldMatrix?,found]
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp [ldMatrix?,found,origin,kind,ldMatrixEventRecord?]

/-- Transfer the complete MMA conjunction when actual record lookups and
program order agree. No result or matching field is omitted. -/
theorem mma_protocol_of_lookup_eq (oldGraph newGraph : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : Mma16816Matching)
    (lookup : newGraph.mma16816?=oldGraph.mma16816?) (order : newGraph.po=oldGraph.po)
    (rules : oldGraph.Mma16816Protocol geometry matching) :
    newGraph.Mma16816Protocol geometry matching where
  form := by simpa only [lookup] using rules.form
  complete := by simpa only [validMma16816Group,lookup] using rules.complete
  unique := by simpa only [lookup] using rules.unique
  generationOrder := by simpa only [lookup,order] using rules.generationOrder
  result := by simpa only [validMma16816Group,lookup] using rules.result

/-- Transfer all ldmatrix form, alignment, group, order and source rules
under exact actual lookup/program-order equality. -/
theorem ld_matrix_protocol_of_lookup_eq (oldGraph newGraph : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : LdMatrixMatching)
    (lookup : newGraph.ldMatrix?=oldGraph.ldMatrix?) (order : newGraph.po=oldGraph.po)
    (rules : oldGraph.LdMatrixProtocol geometry matching) :
    newGraph.LdMatrixProtocol geometry matching where
  form := by simpa only [lookup] using rules.form
  rowAlignment := by simpa only [lookup] using rules.rowAlignment
  complete := by simpa only [validLdMatrixGroup,lookup] using rules.complete
  unique := by simpa only [lookup] using rules.unique
  generationOrder := by simpa only [lookup,order] using rules.generationOrder
  sources := by simpa only [validLdMatrixGroup,lookup] using rules.sources

#print axioms mma_protocol_of_lookup_eq
#print axioms ld_matrix_protocol_of_lookup_eq
end PTX.Model.ExecutionGraph
