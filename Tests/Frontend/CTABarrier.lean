import Frontend

namespace PTX.Model.Tests.CTABarrierSource
open Source

theorem entry_dispatches_barrier :
    Source.decodeEntryOpcode ⟨[],[]⟩ [] "bar.sync" [.literal "0"]=
      .ok (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩) := rfl

def previewResource : Operand:=.immediate (.bits 32 0)
theorem bar_sync_alias :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "0"]=
      .ok (.barrier ⟨.sync,previewResource,none,true⟩) := rfl
theorem barrier_unaligned :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "barrier.cta.sync" [.literal "0"]=
      .ok (.barrier ⟨.sync,previewResource,none,false⟩) := rfl
theorem barrier_aligned :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "barrier.cta.sync.aligned" [.literal "0"]=
      .ok (.barrier ⟨.sync,previewResource,none,true⟩) := rfl
theorem named_count_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "0",.literal "32"]=
      .error "named-count and other CTA barrier forms are not admitted" := rfl
theorem arrive_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.arrive" [.literal "0"]=
      .error "unsupported CTA barrier spelling; full-CTA sync only" := rfl
theorem resource_16_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "16"]=
      .error "CTA barrier resource must be in 0..15" := rfl
theorem resource_negative_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "-1"]=
      .error "constant must fit unsigned 32 bits" := rfl

def barrierRegisterEnv : OperandEnvironment:=⟨[⟨"%r".toList,8,32⟩],[]⟩
theorem dynamic_resource_decoded :
    decodeFullCTABarrierOpcode barrierRegisterEnv "barrier.cta.sync" [.register "%r3"]=
      .ok (.barrier ⟨.sync,.register 3,none,false⟩) := rfl

#print axioms bar_sync_alias
#print axioms barrier_unaligned
#print axioms barrier_aligned
#print axioms named_count_rejected
#print axioms arrive_rejected
#print axioms resource_16_rejected
#print axioms resource_negative_rejected
#print axioms dynamic_resource_decoded
end PTX.Model.Tests.CTABarrierSource
