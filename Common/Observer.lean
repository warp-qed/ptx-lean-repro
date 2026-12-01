import Common.Execution

namespace PTX
def observe {program : List Instr} (e : Execution program) : Mem := e.observed
end PTX
