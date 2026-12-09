import Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules
import Kernels.AmpereTiledMatmul.WitnessOriginProjectionProof
import Kernels.AmpereTiledMatmul.WitnessMatrixIdentityProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def copyOrigins (issuer : ThreadId) (clock : Nat) : List EventOrigin:=
  [.program ⟨issuer,clock,0,0⟩,.asynchronous issuer clock 0 0,.asynchronous issuer clock 0 1]

/-- Exact identity inventory of one original slice, not a replacement
execution. The theorem below derives this list from actual events. -/
def cycleNativeOrigins (issuer : ThreadId) (slice : Nat) : List EventOrigin:=
  copyOrigins issuer (78+15*slice)++copyOrigins issuer (79+15*slice)++
  [.program ⟨issuer,80+15*slice,0,0⟩,.program ⟨issuer,81+15*slice,0,0⟩,
   .program ⟨issuer,82+15*slice,0,0⟩,.program ⟨issuer,82+15*slice,1,1⟩,
   .program ⟨issuer,83+15*slice,0,0⟩]++
  (List.finRange 8).map (fun i=>.program ⟨issuer,83+15*slice,i.val+1,i.val+1⟩)++
  [.program ⟨issuer,84+15*slice,0,0⟩]++
  (List.finRange 4).map (fun i=>.program ⟨issuer,84+15*slice,i.val+1,i.val+1⟩)++
  [.program ⟨issuer,85+15*slice,0,0⟩,
   .program ⟨issuer,86+15*slice,0,0⟩,.program ⟨issuer,86+15*slice,1,1⟩]

theorem actual_slice_native_origins (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) (slice : Nat) (before : slice<p.k.toNat/16) :
    nativeOrigins (runState p profile c.thread (chosenOracle p c tail) (75+15*(slice+1))).events=
      nativeOrigins (runState p profile c.thread (chosenOracle p c tail) (75+15*slice)).events++
        cycleNativeOrigins ((geometry p).threadId c.thread) slice := by
  let thread:=c.thread
  let O:=chosenOracle p c tail
  let steps:=96+15*(p.k.toNat/16)
  let accumulator:=partialProduct p c.initial c.a c.b c.pre c.thread c.active slice
  obtain ⟨s,runBoundary,boundary⟩:=actual_k_history p profile c tail slice (Nat.le_of_lt before)
  have hstart : runState p profile thread O (75+15*slice)=s:=runBoundary
  have hpc : s.pc=75:=boundary.pc
  have hs : s.status=.running:=boundary.status
  have regs : LoopRegisters p thread (AmpereTiledMatmul.Witness.inputs p)
      (pointerAt (aCopySource p thread p.n p.k p.a) slice)
      (pointerAt (bCopySource p thread p.n p.k p.b) slice)
      (counterAt 0 slice) accumulator s:=boundary.registers
  let index:=75+15*slice
  let inputs:=AmpereTiledMatmul.Witness.inputs p
  let a:=pointerAt (aCopySource p thread p.n p.k p.a) slice
  let b:=pointerAt (bCopySource p thread p.n p.k p.b) slice
  let counter:=counterAt 0 slice
  have active : loopInactive counter inputs.k=false:=loop_active_before_tiles p.k slice before
  have hexit : (runState p profile thread O steps).status=.exited:=actual_active_exit p profile c tail
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=loop_guard_at_visit p profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    two_actual_loop_copies p profile thread O steps (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runState p profile thread O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=loop_publication_at_visit p profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runState p profile thread O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,loadBClock,loadBStatus,_⟩:=
    two_actual_matrix_loads p profile thread O steps (index+7)
      hexit published runPublished publishPC publishStatus
  change runState p profile thread O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    actual_mma_at_visit p profile thread O steps (index+9)
      hexit loadB runLoadB loadBPC84 loadBRunning
  change runState p profile thread O (index+10)=product at runProduct
  have regsA : LoopRegisters p thread inputs a b counter accumulator loadA := by
    rw [validA.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator published publishRegs
      loadAInstruction dA load_a_destinations
  have regsB : LoopRegisters p thread inputs a b counter accumulator loadB := by
    rw [validB.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator loadA regsA
      loadBInstruction dB load_b_destinations
  have regsProduct : LoopRegisters p thread inputs a b counter d.result product := by
    rw [validMma.2.2.2.2.2.2]
    exact LoopRegisters.after_mma p thread inputs a b counter accumulator loadB regsB d
  have productPC85 : product.pc=85:=by rw [productPC,loadBPC84]
  have productRunning : product.status=.running:=productStatus.trans loadBRunning
  have runTail:=actual_loop_tail p profile thread O (index+10) product a b counter
    runProduct productPC85 productRunning regsProduct.aSource regsProduct.bSource regsProduct.counter
  change runState p profile thread O (index+15)=tailPrefix p thread product a b counter 4 at runTail




  have startClock : s.instruction=index+1:=by
    have known:=boundary.clock
    dsimp only [index]
    omega
  have pubQuery : published.query=2+26*slice:=by
    rw [publishFrame.2.2.2.1,copyQuery,guardFrame.2.1,boundary.query]
    omega
  let sliceIndex : Fin (p.k.toNat/16):=⟨slice,before⟩
  have dataAEq:=a_actual_data_unique p c tail sliceIndex published loadA dA pubQuery publishRegs.aRow validA
  have aQuery : loadA.query=15+26*slice:=by
    rw [validA.nextState]
    change published.query+13=15+26*slice
    rw [pubQuery]
    omega
  have dataBEq:=b_actual_data_unique p c tail sliceIndex loadA loadB dB aQuery regsA.bRow validB
  have orderA : dA.order=EventOrder.identity 8:=by rw [dataAEq];rfl
  have orderB : dB.order=EventOrder.identity 4:=by rw [dataBEq];rfl
  obtain ⟨payloadA,accessA,_,_,_,_,readAEq,_,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source guarded (geometry p) thread (memory p) O
      copyAInstruction a ((sharedACopy p thread).setWidth 64) 16 (by decide)
      readA writeA queryA dataA (by rfl)
  obtain ⟨payloadB,accessB,_,_,_,_,readBEq,_,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source copyA (geometry p) thread (memory p) O
      copyBInstruction b ((sharedBCopy p thread).setWidth 64) 8 (by decide)
      readB writeB queryB dataB (by rfl)
  rw [readAEq,readBEq] at copyEvents
  have guardClock : guarded.instruction=78+15*slice:=by
    rw [guardFrame.2.2.1,startClock]
    dsimp only [index]
    omega
  have secondCopyClock : guarded.instruction+1=79+15*slice:=by rw [guardClock];omega
  have commitClock : copyB.instruction=80+15*slice:=by rw [copyInstruction,guardClock];omega
  have waitClock : copyB.instruction+1=81+15*slice:=by rw [commitClock];omega
  have publishClock : copyB.instruction+2=82+15*slice:=by rw [commitClock];omega
  have pubClock : published.instruction=83+15*slice:=by rw [publishFrame.2.1,commitClock];omega
  have aClock : loadA.instruction=84+15*slice:=by
    rw [validA.nextState]
    change published.instruction+1=84+15*slice
    rw [pubClock]
    omega
  have bClock : loadB.instruction=85+15*slice:=by rw [loadBClock,pubClock];omega
  have tailClock : product.instruction=86+15*slice:=by
    rw [validMma.2.2.2.2.2.2]
    change loadB.instruction+1=86+15*slice
    rw [bClock]
    omega
  change nativeOrigins (runState p profile thread O (index+15)).events=
    nativeOrigins (runState p profile thread O index).events++
      cycleNativeOrigins ((geometry p).threadId thread) slice
  rw [runTail,hstart,tail_native_origins,tailClock,validMma.2.2.2.2.2.2,mma_next_native_origins,bClock,
    validB.nextState,matrix_load_native_origins dB loadA (geometry p) thread orderB,aClock,
    validA.nextState,matrix_load_native_origins dA published (geometry p) thread orderA,pubClock,
    publication_native_origins,waitClock,publishClock,commitClock,copyEvents,
    native_origins_append,native_origins_append,copy_native_origins,copy_native_origins,
    guardFrame.2.2.2.1,secondCopyClock,guardClock]
  simp only [cycleNativeOrigins,copyOrigins,loadAInstruction,loadBInstruction,LdMatrixCount.registers,
    List.append_assoc,List.cons_append,List.nil_append]

#print axioms actual_slice_native_origins
end AmpereTiledMatmul.Witness
