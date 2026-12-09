import Common.Proof

namespace PTX.Model.Tests.OrdinarySpaces

def cluster : ClusterId := ⟨0,0,0⟩
def cta : CTAId := ⟨cluster,0⟩
def thread : ThreadId := ⟨cta,0,0⟩

theorem weak_constant_load_remains_allowed :
    ordinaryMemorySemanticsIn .weak (.constant 0) = true := rfl
theorem weak_entry_parameter_load_remains_allowed :
    ordinaryMemorySemanticsIn .weak (.kernelParam 0 0) = true := rfl
theorem weak_local_load_remains_allowed :
    ordinaryMemorySemanticsIn .weak (.local thread) = true := rfl
theorem volatile_local_remains_allowed :
    ordinaryMemorySemanticsIn .volatile (.local thread) = true := rfl
theorem volatile_global_remains_allowed :
    ordinaryMemorySemanticsIn .volatile (.global 0) = true := rfl
theorem volatile_shared_remains_allowed :
    ordinaryMemorySemanticsIn .volatile (.shared cta) = true := rfl
theorem volatile_constant_rejected :
    ordinaryMemorySemanticsIn .volatile (.constant 0) = false := rfl
theorem volatile_entry_parameter_rejected :
    ordinaryMemorySemanticsIn .volatile (.kernelParam 0 0) = false := rfl
theorem relaxed_local_rejected :
    ordinaryMemorySemanticsIn .relaxed (.local thread) = false := rfl
theorem acquire_local_rejected :
    ordinaryMemorySemanticsIn .acquire (.local thread) = false := rfl
theorem release_local_rejected :
    ordinaryMemorySemanticsIn .release (.local thread) = false := rfl
theorem acquire_constant_rejected :
    ordinaryMemorySemanticsIn .acquire (.constant 0) = false := rfl
theorem relaxed_entry_parameter_rejected :
    ordinaryMemorySemanticsIn .relaxed (.kernelParam 0 0) = false := rfl
theorem acquire_global_remains_allowed :
    ordinaryMemorySemanticsIn .acquire (.global 0) = true := rfl
theorem acquire_shared_remains_allowed :
    ordinaryMemorySemanticsIn .acquire (.shared cta) = true := rfl
theorem release_global_remains_allowed :
    ordinaryMemorySemanticsIn .release (.global 0) = true := rfl
theorem release_shared_remains_allowed :
    ordinaryMemorySemanticsIn .release (.shared cta) = true := rfl
theorem constant_is_not_writable :
    ordinaryStoreWritable (.constant 0) = false := rfl
theorem entry_parameters_are_not_writable :
    ordinaryStoreWritable (.kernelParam 0 0) = false := rfl
theorem global_remains_writable :
    ordinaryStoreWritable (.global 0) = true := rfl
theorem shared_remains_writable :
    ordinaryStoreWritable (.shared cta) = true := rfl
theorem local_remains_writable :
    ordinaryStoreWritable (.local thread) = true := rfl
theorem device_function_frames_not_entry_parameters :
    ordinaryStoreWritable (.functionParam thread 0) = true := rfl

end PTX.Model.Tests.OrdinarySpaces
