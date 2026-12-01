import Common.PTX

/-! Check the foundational lemmas only. This file does not assert completion
of the PTX model or migration of either kernel. -/
#print axioms PTX.Model.Rel.tc_trans
#print axioms PTX.Model.Footprint.at_mem
#print axioms PTX.Model.Scope.includes_trans
#print axioms PTX.Model.represented_real_unique
#print axioms PTX.Model.ByteGraph.rmw_cannot_read_own_write
#print axioms PTX.Model.ByteGraph.initial_not_after_write
#print axioms PTX.Model.ByteGraph.observer_source_of_latest
#print axioms PTX.Model.ByteGraph.observer_value_of_latest
#print axioms PTX.Model.ByteGraph.observer_value_of_no_write
