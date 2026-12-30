/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesUnchunkedDecomp
import LibsignalBinary.Proofs.Common.FastSep

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked

open AsmCore (leBytes128)
open AsmCore.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp sepConj sepExists
  AbiSpec AbiCallOk ptsTo ptsToU64 ptsToU8 ptsToUninit tpidrOwn length_leBytes128)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator
  V1State spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn
  AuthenticatorOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  UnchunkedEkSentCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn
  EkSentCt1ReceivedResultOwn authFromPbCallSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (ekSentCt1RecvFromPbAtom
  authFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps OptAuthMaxOk
  freeBlockNoRefundSpec dealloc_no_refund_ok DropVecSlot dqHalf
  auth_keys_le_max_of_phys pack_byteVec_hdr pack_stateDecode_err
  forget_vec_hdr24 ofNat64_eq_zero_iff_of_lt add_ofNat_bound
  spqrByteVecOwn_to_dropVecSlot)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (split_out_err prepare_auth_half_split
  rejoin_auth_half_reclaim forget_optProtoAuth_none forget_u64 pack_auth_hdrs
  reclaim_ite_buf finish_budget_post split_ptsTo128)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec callConvToCallSig?_aapcs64C)
open ProofLib.Arm64.V5
open GeneratedLean.VDec.SpqrV5StatesUnchunkedDecomp (spqrStatesUnchunked_cc
  spqrStatesUnchunked_ccTable spqrStatesUnchunked_hints spqrStatesUnchunked_l1)
open scoped LibsignalBinary.Proofs.Common.FastSep

public section

@[expose] def ekSentCt1RecvFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pb : V1State.Unchunked.EkSentCt1Received) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authPhysNeed a

@[expose] def ekSentCt1RecvFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pb : V1State.Unchunked.EkSentCt1Received) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authSlotsNeed a

@[expose] def ekSentCt1RecvFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0x90 + Nat.max deps.authStackNeed deps.deallocSN

/-- Internal Rust ABI contract for `EkSentCt1Received::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def ekSentCt1RecvFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x68 ∗
    UnchunkedEkSentCt1ReceivedPBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      EkSentCt1ReceivedResultOwn (F := F) block outPtr .full
        (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0x68 ∗
      heap physAfter slotsAfter

end

/-! ### Tail-alloca IR view & V5 lowering bridge

`EkSentCt1Received::from_pb` allocates a 96-byte local frame slot (`ab 0`) and also
tail-calls `__rust_dealloc` (`B16`). Splitting the tail call to symbol `2` in
`tailAllocCallees` lets `arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc` keep
non-tail `dealloc` calls (`sym 1`) frame-preserving while surrendering `|==> allocaRes`
on the tail call (`sym 2`) for arbitrary symbolic `deps.deallocSN`. -/

private def ekHintsTail : Arm64AtomHints :=
  { spqrStatesUnchunked_hints with
    tailAllocCallees :=
      [{ sym := 2, target := .sym rustDeallocSym false, addend := 0,
         ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] }] }

private def remapTailDealloc (fn : V4Fn) : V4Fn :=
  { fn with
    blocks := fn.blocks.map fun b =>
      match b.term with
      | .tailCall 1 2 args => { b with term := .tailCall 2 2 args }
      | _ => b }

private def ekL1Tail : V4Fn := remapTailDealloc spqrStatesUnchunked_l1

private def ekL2Tail : V4Fn := ProofLib.V4.L2.raiseFn .erased ekL1Tail {}

private theorem ekHintsTail_callees :
    ekHintsTail.callees =
      [{ sym := 0, target := .atom authFromPbAtom.id 0, addend := 0, ccId := 1, stackNeed := 0,
         flavor := .sysv, preserveDRegs := [] },
       { sym := 1, target := .sym rustDeallocSym false, addend := 0, ccId := 2, stackNeed := 0,
         flavor := .sysv, preserveDRegs := [] }] := by decide +kernel

private theorem ekHintsTail_frameSize : ekHintsTail.frameSize = 0x90 := by decide +kernel

private theorem ekL1Tail_atom_ok :
    checkArm64Atom ekSentCt1RecvFromPbAtom spqrStatesUnchunked_ccTable ekHintsTail ekL1Tail = true := by
  decide +kernel

private def authV4Spec {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outP pbP : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs =>
      ⌜xs = [outP, pbP] ∧
        outP.toNat + 0x30 ≤ 2 ^ 64 ∧ pbP.toNat + 0x30 ≤ 2 ^ 64 ∧
        deps.authPhysNeed a ≤ pa ∧ deps.authSlotsNeed a ≤ sa⌝ ∗
      ptsToUninit outP 0x30 ∗
      ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗
      m.Heap pa sa)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa - deps.authPhysNeed a ≤ physAfter ∧ sa - deps.authSlotsNeed a ≤ slotsAfter⌝ ∗
        AuthenticatorOwn m.Block outP .full (Authenticator.fromPb a) ∗
        ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗
        m.Heap physAfter slotsAfter)

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0
    (fun xs =>
      ⌜xs.head? = some ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa)
    (fun _ _ => m.Heap pa sa)

private def ekSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr authFromPbAtom.id
  | 1 => pl.symAddr rustDeallocSym
  | 2 => pl.symAddr rustDeallocSym
  | _ => pl.atomAddr ekSentCt1RecvFromPbAtom.id

private def ekEnvCtx {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := ekSymAddr pl
  callConvs := spqrStatesUnchunked_ccTable
  calls := fun sym ccId sp =>
    (sym = 0 ∧ ccId = 1 ∧
      ∃ (outP pbP : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat),
        a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ ∧
        sp = authV4Spec deps outP pbP a pa sa) ∨
    (sym = 1 ∧ ccId = 2 ∧
      ∃ (ptr : BitVec 64) (req pa sa : Nat),
        sp = deallocV4Spec m ptr req pa sa) ∨
    (sym = 2 ∧ ccId = 2 ∧
      ∃ (ptr : BitVec 64) (req pa sa : Nat),
        sp = V4CallSpec.withTailAlloca ekL1Tail.allocas ab (deallocV4Spec m ptr req pa sa))
  callsInd := fun _ _ _ => False

private theorem ek_veneers_loaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrStatesFromPbPlacement pl) :
    ctx ⊢ AtomVeneersLoaded ekSentCt1RecvFromPbAtom pl := by
  have hrel : emp ⊢ AtomVeneersLoaded ekSentCt1RecvFromPbAtom pl := by
    apply atomVeneersLoaded_of_relocs
    intro r hmem hkind
    have hoff : r.offset ∈ [0x4c, 0x9c, 0xd4, 0xe8, 0xfc, 0x124, 0x144] := by
      have : ∀ r ∈ ekSentCt1RecvFromPbAtom.relocs,
          (r.kind = .call26 ∨ r.kind = .jump26) →
          r.offset ∈ [0x4c, 0x9c, 0xd4, 0xe8, 0xfc, 0x124, 0x144] := by decide +kernel
      exact this r hmem hkind
    exact hpl.ven_ek_sent_ct1 r.offset hoff
  exact AtomSep.Entails.trans (by sep_perm) hrel

private theorem ek_lower_l2 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id) ctx
      (ekEnvCtx deps) spqrStatesUnchunked_cc (ekSentCt1RecvFromPbStackNeed deps) .sysv
      (FrameChunksAbLayout ekHintsTail.frameSize ekHintsTail.chunks) ekL2Tail := by
  have hL1 : Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id) ctx
      (ekEnvCtx deps) spqrStatesUnchunked_cc
      (ekHintsTail.frameSize + Nat.max deps.authStackNeed deps.deallocSN) .sysv
      (FrameChunksAbLayout ekHintsTail.frameSize ekHintsTail.chunks) ekL1Tail := by
    refine arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit ekSentCt1RecvFromPbAtom pl
      ctx spqrStatesUnchunked_ccTable spqrStatesUnchunked_cc ekHintsTail ekL1Tail
      (ekEnvCtx deps) (Nat.max deps.authStackNeed deps.deallocSN)
      (fun d => if d.sym == 0 then deps.authStackNeed else deps.deallocSN)
      (tailAllocStack := fun _ => deps.deallocSN)
      (hcc := by decide +kernel)
      (hPres := by
        intro l hl
        simp only [Arm64Loc.aapcs64Preserved, spqrStatesUnchunked_cc,
          List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        tauto)
      (hCode := hcode) (hVen := ek_veneers_loaded hpl) (hChk := ekL1Tail_atom_ok)
      (hStackLe := by
        intro d hd
        rw [ekHintsTail_callees] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_left _ _
        · simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_max_right _ _)
      (hTailAllocStackLe := by
        intro d hd
        simp only [ekHintsTail, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        rw [ekHintsTail_frameSize]
        exact Nat.le_add_left_of_le (Nat.le_max_right _ _))
      (hCalls := by
        intro ab desc calleeCc sig spec _hab hmem hcc hsig hcall
        rw [ekHintsTail_callees] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · dsimp only [ekEnvCtx] at hcall
          rcases hcall with ⟨_, _, outP, pbP, a, pa, sa, hr, hm, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
          · have hccEq : calleeCc = aapcs64CallConv 2 1 0 0 false := by
              have : spqrStatesUnchunked_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
              rw [this] at hcc; exact (Option.some.inj hcc).symm
            subst hccEq
            have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 2 1 deps.authStackNeed .sysv := by
              have h1 := callConvToCallSig?_aapcs64C 2 1 deps.authStackNeed .sysv
              simp only [beq_self_eq_true, ↓reduceIte] at hsig
              rw [h1] at hsig; exact (Option.some.inj hsig).symm
            subst hsigEq
            refine ⟨by rfl, ?_⟩
            have hres : pl.resolveTarget (.atom authFromPbAtom.id 0) 0 = pl.atomAddr authFromPbAtom.id := by
              simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
                AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
                BitVec.add_zero]
            rw [hres]
            refine fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1)
              (hOk := deps.auth_from_pb_ok outP pbP dqHalf a pa sa hr hm) (le_refl _) ?_ ?_
            · intro rb
              simp only [aapcs64GprVals, authFromPbCallSpec, List.cons.injEq, and_true, and_assoc]
              exact AtomSep.Entails.rfl
            · intro _ _
              exact AtomSep.Entails.rfl
          · cases h01
          · cases h02
        · dsimp only [ekEnvCtx] at hcall
          rcases hcall with ⟨h10, _⟩ | ⟨_, _, ptr, req, pa, sa, rfl⟩ | ⟨h12, _⟩
          · cases h10
          · have hccEq : calleeCc = aapcs64CallConv 3 0 0 0 false := by
              have : spqrStatesUnchunked_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) := by decide +kernel
              rw [this] at hcc; exact (Option.some.inj hcc).symm
            subst hccEq
            have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 3 0 deps.deallocSN .sysv := by
              have h1 := callConvToCallSig?_aapcs64C 3 0 deps.deallocSN .sysv
              simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsig
              rw [h1] at hsig; exact (Option.some.inj hsig).symm
            subst hsigEq
            refine ⟨by rfl, ?_⟩
            have hres : pl.resolveTarget (.sym rustDeallocSym false) 0 = pl.symAddr rustDeallocSym := by
              simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
                AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
                BitVec.add_zero]
            rw [hres]
            refine fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 0)
              (hOk := dealloc_no_refund_ok deps ptr req pa sa) (le_refl _) ?_ ?_
            · intro rb
              simp only [aapcs64GprVals, freeBlockNoRefundSpec, List.head?_cons, Option.some.injEq]
              exact AtomSep.Entails.rfl
            · intro _ _
              exact AtomSep.Entails.rfl
          · cases h12)
      (hTailAllocCalls := by
        intro ab desc calleeCc sig spec _hab hmem hcc hsig hcall
        simp only [ekHintsTail, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        dsimp only [ekEnvCtx] at hcall
        rcases hcall with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, _, ptr, req, pa, sa, rfl⟩
        · cases h20
        · cases h21
        · have hccEq : calleeCc = aapcs64CallConv 3 0 0 0 false := by
            have : spqrStatesUnchunked_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) := by decide +kernel
            rw [this] at hcc; exact (Option.some.inj hcc).symm
          subst hccEq
          have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 3 0 deps.deallocSN .sysv := by
            have h1 := callConvToCallSig?_aapcs64C 3 0 deps.deallocSN .sysv
            rw [h1] at hsig; exact (Option.some.inj hsig).symm
          subst hsigEq
          refine ⟨by rfl, deallocV4Spec m ptr req pa sa, ?_, ?_, ?_⟩
          · intro args
            exact AtomSep.bupd_frame_r _ _
          · intro _ _
            exact AtomSep.Entails.rfl
          · have hres : pl.resolveTarget (.sym rustDeallocSym false) 0 = pl.symAddr rustDeallocSym := by
              simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
                AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
                BitVec.add_zero]
            rw [hres]
            refine fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 0)
              (hOk := dealloc_no_refund_ok deps ptr req pa sa) (le_refl _) ?_ ?_
            · intro rb
              simp only [aapcs64GprVals, freeBlockNoRefundSpec, List.head?_cons, Option.some.injEq]
              exact AtomSep.Entails.rfl
            · intro _ _
              exact AtomSep.Entails.rfl)
  have hPersEmp : arm64V4Arch.logic.Persistent emp := by
    change AtomSep.SepPersistent emp; infer_instance
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp ekL2Tail ekL1Tail :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp hPersEmp ekL1Tail {}
      (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  have hL2 := hL1.of_refines (hAlloc := (ProofLib.V4.L2.raiseFn_meta .erased ekL1Tail {}).2.2)
    (by sep_perm) hRef
  have hSn : ekHintsTail.frameSize + Nat.max deps.authStackNeed deps.deallocSN =
      ekSentCt1RecvFromPbStackNeed deps := by
    rw [ekHintsTail_frameSize]; rfl
  rw [hSn] at hL2
  exact hL2

private theorem heap_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) :
    m.Heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ m.Heap pa sa := by
  rw [m.heap_eq_errno_sep pa sa]
  unfold VerifiedLibraries.MuslRust.ErrnoOwn
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun tp => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun ev => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tp)
  have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
    rw [← AtomSep.pers_dup (tpidrOwn .discarded tp)]; exact AtomSep.Entails.rfl
  have hperm : ((tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp) ∗
        AtomSep.ptsToU32 (tp - 0xa4#64) .full ev) ∗ m.HeapCore pa sa ⊢
      tpidrOwn .discarded tp ∗
        (tpidrOwn .discarded tp ∗ AtomSep.ptsToU32 (tp - 0xa4#64) .full ev) ∗
        m.HeapCore pa sa := by sep_perm
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.sepConj_mono hdup AtomSep.Entails.rfl) AtomSep.Entails.rfl) ?_
  refine AtomSep.Entails.trans hperm
    (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.Entails.trans ?_
        (AtomSep.sepExists_intro
          (fun t : BitVec 64 =>
            (∃ₛ errnoVal : BitVec 32,
              tpidrOwn .discarded t ∗ AtomSep.ptsToU32 (t - 0xa4#64) .full errnoVal) ∗
            m.HeapCore pa sa) tp)))
  exact AtomSep.sepConj_mono
    (AtomSep.sepExists_intro
      (fun errnoVal : BitVec 32 =>
        tpidrOwn .discarded tp ∗ AtomSep.ptsToU32 (tp - 0xa4#64) .full errnoVal) ev)
    AtomSep.Entails.rfl

private theorem reaches_of_tpidrWithEnv_dupTpidr
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {rb : AtomSep.MachineRegs} {cap : Nat} {pre : SepProp}
    {post : List Val → SepProp} {abiPost : AtomSep.MachineRegs → SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed .sysv abPred fn)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackNeed ≤ cap)
    (hPreTp : pre ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ pre)
    (hPost : ∀ rb' : AtomSep.MachineRegs, post (readCallConvRets cc rb') ⊢ abiPost rb')
    (hWp : ∀ (tp : BitVec 64) (ab : AllocaId → BitVec 64),
      abPred ab →
      (pre ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (fun rets => |==> post rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AtomSep.Reaches onExit entry
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ pre)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : AtomSep.MachineRegs,
        ⌜AtomSep.CalleeSavedPreserved rb rb'⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ abiPost rb') := by
  refine AtomSep.Reaches.mono_pre
    (AtomSep.Entails.trans
      (AtomSep.sepConj_mono AtomSep.Entails.rfl
        (AtomSep.sepConj_mono AtomSep.Entails.rfl
          (AtomSep.sepConj_mono AtomSep.Entails.rfl hPreTp)))
      (by
        rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
          AtomSep.sepExists_sepConj_right]
        exact AtomSep.Entails.rfl)) ?_
  refine AtomSep.Reaches.exists_left fun tp => ?_
  obtain ⟨ab, hab, hreach⟩ := hLower tp rb cap post post hsp hcap
  refine hreach.mono_pre ?_ |>.mono_post ?_
  · have hstep : ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        tpidrOwn .discarded tp ∗ pre ⊢
        (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ pre) ∗
        tpidrOwn .discarded tp := by sep_perm
    refine AtomSep.Entails.trans hstep ?_
    refine AtomSep.sepConj_mono
      (AtomSep.sepConj_mono AtomSep.Entails.rfl
        (AtomSep.sepConj_mono AtomSep.Entails.rfl
          (AtomSep.sepConj_mono AtomSep.Entails.rfl
            (AtomSep.sepImp_intro
              (AtomSep.Entails.trans (hWp tp ab hab) (uninitBupd_intro arm64V4Arch.logic _))))))
      AtomSep.Entails.rfl
  · intro pc'
    refine AtomSep.Entails.trans (by rw [AtomSep.sepConj_assoc]; exact AtomSep.Entails.rfl) ?_
    refine AtomSep.sepConj_mono AtomSep.Entails.rfl ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun rb' =>
      AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
    refine AtomSep.Entails.trans (by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]; exact AtomSep.Entails.rfl) ?_
    refine AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl
        (AtomSep.sepConj_mono AtomSep.Entails.rfl ?_))
    have hdrop : (post (readCallConvRets cc rb') ∨ₛ post (readCallConvRets cc rb')) ∗
        tpidrOwn .discarded tp ⊢
        post (readCallConvRets cc rb') ∨ₛ post (readCallConvRets cc rb') := by sep_perm
    exact AtomSep.Entails.trans hdrop (AtomSep.sepOr_elim (hPost rb') (hPost rb'))

/-! ### V5 Block Helpers -/

private theorem pack_ekSentCt1_err {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (bs23 tail : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (h23 : bs23.length = 23) (htail : tail.length = 72) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ⊢
      EkSentCt1ReceivedResultOwn (F := F) block outPtr .full (.error (.err .stateDecode)) := by
  have herr_bnd : (outPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 :=
    add_ofNat_bound hbnd (off := 8) (sz := 0x18) (by omega)
  have h9 : outPtr + 8#64 + 1#64 = outPtr + 9#64 := by bv_omega
  have herr := pack_stateDecode_err (outPtr + 8#64) bs23 herr_bnd h23
  rw [h9] at herr
  dsimp only [EkSentCt1ReceivedResultOwn]
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tail)
  refine AtomSep.pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
  have hperm : ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ⊢
      ptsToU64 outPtr .full vecNoneNicheWord ∗
      (ptsToU8 (outPtr + 8#64) .full 0#8 ∗ ptsTo (outPtr + 9#64) .full bs23) ∗
      ptsTo (outPtr + 0x20#64) .full tail := by sep_perm
  exact AtomSep.Entails.trans hperm
    (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono herr AtomSep.Entails.rfl))

private abbrev ekWpBlk {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (finalPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased (ekEnvCtx deps ab) { tlsBase := tp } ekL2Tail ab
    (fun rets => |==> (allocaRes ekL2Tail.allocas ab ∗ finalPost rets))
    (fun rets => |==> finalPost rets)
    (fun out _ => onExit out) blkId args

private theorem wpOps_bupd_store {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P P' : SepProp}
    (hUpd : P ⊢ |==> P')
    (hCont : P' ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
  AtomSep.Entails.trans hUpd (AtomSep.Entails.trans (AtomSep.bupd_mono hCont)
    (ProofLib.Core.V5.instElimBupdWpOpsStore arm64V4Arch envCtx cfg ab onExit
      w addrVar valVar rest env k).elim_bupd)

private theorem wpOps_call_auth_v5 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P Frm : SepProp}
    (outP pbP : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 outP, .int .w64 pbP])
    (hr : a.rootKey.length ≤ MAX_MALLOC_REQ)
    (hm : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hout : outP.toNat + 0x30 ≤ 2 ^ 64) (hpb : pbP.toNat + 0x30 ≤ 2 ^ 64)
    (hpa : deps.authPhysNeed a ≤ pa) (hsa : deps.authSlotsNeed a ≤ sa)
    (hPre : P ⊢ (ptsToUninit outP 0x30 ∗ ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗
      m.Heap pa sa) ∗ Frm)
    (hCont : ∀ (ret0 : BitVec 64) (pa1 sa1 : Nat),
      pa - deps.authPhysNeed a ≤ pa1 → sa - deps.authSlotsNeed a ≤ sa1 →
      (AuthenticatorOwn m.Block outP .full (Authenticator.fromPb a) ∗
        ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗ m.Heap pa1 sa1 ∗ Frm) ⊢
      wpOps arm64V4Arch .erased (ekEnvCtx deps ab) { tlsBase := tp } ab
        (fun out _ => onExit out) rest (.int .w64 ret0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (ekEnvCtx deps ab) { tlsBase := tp } ab
      (fun out _ => onExit out) (.call 0 1 argVars :: rest) env k := by
  have hCall : arm64V4Arch.hasCall (ekEnvCtx deps ab) 0 1 (authV4Spec deps outP pbP a pa sa) :=
    Or.inl ⟨rfl, rfl, outP, pbP, a, pa, sa, hr, hm, rfl⟩
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule
    arm64V4Arch (ekEnvCtx deps ab) { tlsBase := tp } ab (fun out _ => onExit out)
    (spec := authV4Spec deps outP pbP a pa sa) (F := Frm) hCall ?_ ?_
  · rw [hArgs]
    refine AtomSep.Entails.trans hPre (AtomSep.sepConj_mono ?_ AtomSep.Entails.rfl)
    dsimp only [authV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, hout, hpb, hpa, hsa⟩ AtomSep.Entails.rfl
  · intro rets
    rw [hArgs]
    dsimp only [authV4Spec, mkV4GprSpec]
    cases rets with
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact AtomSep.pure_sepConj_elim_left fun h => False.elim h
    | cons r0 restR =>
      cases r0 with
      | int w v =>
        cases w with
        | w64 =>
          cases restR with
          | cons _ _ =>
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            exact AtomSep.pure_sepConj_elim_left fun h => False.elim h
          | nil =>
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse_cons,
              List.reverse_nil, List.nil_append, List.singleton_append]
            change ((∃ₛ pa1 : Nat, ∃ₛ sa1 : Nat,
                ⌜pa - deps.authPhysNeed a ≤ pa1 ∧ sa - deps.authSlotsNeed a ≤ sa1⌝ ∗
                AuthenticatorOwn m.Block outP .full (Authenticator.fromPb a) ∗
                ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗ m.Heap pa1 sa1) ∗ Frm) ⊢ _
            rw [AtomSep.sepExists_sepConj_left]
            refine AtomSep.sepExists_elim fun pa1 => ?_
            rw [AtomSep.sepExists_sepConj_left]
            refine AtomSep.sepExists_elim fun sa1 => ?_
            have hpull : (⌜pa - deps.authPhysNeed a ≤ pa1 ∧ sa - deps.authSlotsNeed a ≤ sa1⌝ ∗
                AuthenticatorOwn m.Block outP .full (Authenticator.fromPb a) ∗
                ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗ m.Heap pa1 sa1) ∗ Frm ⊢
                ⌜pa - deps.authPhysNeed a ≤ pa1 ∧ sa - deps.authSlotsNeed a ≤ sa1⌝ ∗
                (AuthenticatorOwn m.Block outP .full (Authenticator.fromPb a) ∗
                ProtoAuthenticatorOwn m.Block pbP dqHalf a ∗ m.Heap pa1 sa1 ∗ Frm) := by sep_perm
            refine AtomSep.Entails.trans hpull
              (AtomSep.pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => hCont v pa1 sa1 hpa1 hsa1)
        | w8 | w16 | w32 =>
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          exact AtomSep.pure_sepConj_elim_left fun h => False.elim h
      | v128 _ | bool _ =>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        exact AtomSep.pure_sepConj_elim_left fun h => False.elim h

private theorem wpOps_nil_br_v5 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {blkId tgt : BlockId} {argVars : List VarId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt argVars) env') :=
  ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch)
    (ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) h)

private theorem wpOps_call_dealloc_v5 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P Frm : SepProp}
    (ptr cap : BitVec 64) (req pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 cap, .int .w64 1#64])
    (hne : ptr ≠ 0#64)
    (hPre : P ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ Frm)
    (hCont : (m.Heap pa sa ∗ Frm) ⊢
      wpOps arm64V4Arch .erased (ekEnvCtx deps ab) { tlsBase := tp } ab
        (fun out _ => onExit out) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (ekEnvCtx deps ab) { tlsBase := tp } ab
      (fun out _ => onExit out) (.call 1 2 argVars :: rest) env k := by
  have hCall : arm64V4Arch.hasCall (ekEnvCtx deps ab) 1 2 (deallocV4Spec m ptr req pa sa) :=
    Or.inr (Or.inl ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩)
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule
    arm64V4Arch (ekEnvCtx deps ab) { tlsBase := tp } ab (fun out _ => onExit out)
    (spec := deallocV4Spec m ptr req pa sa) (F := Frm) hCall ?_ ?_
  · rw [hArgs]
    refine AtomSep.Entails.trans hPre (AtomSep.sepConj_mono ?_ AtomSep.Entails.rfl)
    dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, hne⟩ AtomSep.Entails.rfl
  · intro rets
    rw [hArgs]
    dsimp only [deallocV4Spec, mkV4GprSpec]
    cases rets with
    | nil => exact hCont
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact AtomSep.pure_sepConj_elim_left fun h => False.elim h

private theorem wpTerm_tailCall_dealloc_v5 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env : List Val}
    {P Frm : SepProp} (ptr cap : BitVec 64) (req pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 cap, .int .w64 1#64])
    (hne : ptr ≠ 0#64)
    (hPre : P ⊢ ((|==> allocaRes ekL1Tail.allocas ab) ∗
      (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa)) ∗ Frm)
    (hCont : (m.Heap pa sa ∗ Frm) ⊢ tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased (ekEnvCtx deps ab) blkId jump post tailPost
      (.tailCall 2 2 argVars) env := by
  have hCall : arm64V4Arch.hasCall (ekEnvCtx deps ab) 2 2
      (V4CallSpec.withTailAlloca ekL1Tail.allocas ab (deallocV4Spec m ptr req pa sa)) :=
    Or.inr (Or.inr ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩)
  refine ProofLib.V4.Tactics.wpTerm_tailCall_erased
    (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca ekL1Tail.allocas ab (deallocV4Spec m ptr req pa sa))
    (F := Frm) hCall ?_ ?_
  · rw [hArgs]
    refine AtomSep.Entails.trans hPre (AtomSep.sepConj_mono ?_ AtomSep.Entails.rfl)
    refine AtomSep.sepConj_mono AtomSep.Entails.rfl ?_
    dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, hne⟩ AtomSep.Entails.rfl
  · intro rets
    rw [hArgs]
    dsimp only [V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec]
    cases rets with
    | nil => exact hCont
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact AtomSep.pure_sepConj_elim_left fun h => False.elim h

private theorem wp_b20_ret {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {P : SepProp} (h : P ⊢ |==> (allocaRes ekL2Tail.allocas ab ∗ finalPost [])) :
    P ⊢ ekWpBlk deps tp ab finalPost 20 [] := by
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  exact h

private theorem wp_b15_drop_ct1 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {P Frm : SepProp} (pbPtr bufPtr : BitVec 64) (cap pa sa : Nat)
    (hne : bufPtr ≠ 0#64)
    (hPre : P ⊢ (|==> allocaRes ekL1Tail.allocas ab) ∗
      ptsToU64 (pbPtr + 0x20#64) .full bufPtr ∗
      ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap pa sa ∗ Frm)
    (hDone : (ptsToU64 (pbPtr + 0x20#64) .full bufPtr ∗ m.Heap pa sa ∗ Frm) ⊢ |==> finalPost []) :
    P ⊢ ekWpBlk deps tp ab finalPost 15 [.int .w64 (BitVec.ofNat 64 cap), .int .w64 pbPtr] := by
  refine AtomSep.Entails.trans hPre ?_
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  refine wpTerm_tailCall_dealloc_v5 deps bufPtr (BitVec.ofNat 64 cap) cap pa sa rfl hne
    (Frm := ptsToU64 (pbPtr + 0x20#64) .full bufPtr ∗ Frm) (by sep_perm) ?_
  exact AtomSep.Entails.trans (by sep_perm) hDone

private theorem elim_spqrByteVecOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {Frm Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else
          ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          m.Block bufPtr cap) ∗ Frm) ⊢ Q) :
    (SpqrByteVecOwn m.Block ptr .full bs ∗ Frm) ⊢ Q := by
  dsimp only [SpqrByteVecOwn]
  simp only [↓reduceIte]
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h24, hle, hcap63, hne, hbuf⟩ => ?_
  exact AtomSep.Entails.trans (by sep_perm) (h cap bufPtr h24 hle hcap63 hne hbuf)

private theorem elim_dropVecSlot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) {Frm Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      ptr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full lenWord ∗
        (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) ∗ Frm) ⊢ Q) :
    (DropVecSlot m ptr ∗ Frm) ⊢ Q := by
  dsimp only [DropVecSlot]
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun lenWord => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h24, hcap63, hne, hbuf⟩ => ?_
  exact AtomSep.Entails.trans (by sep_perm) (h cap bufPtr lenWord h24 hcap63 hne hbuf)

private theorem wp_b14_drop_ct1 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {Frm : SepProp} (pbPtr : BitVec 64) (pa sa : Nat)
    (hDone : (ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm) ⊢ |==> finalPost []) :
    ((|==> allocaRes ekL1Tail.allocas ab) ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
      m.Heap pa sa ∗ Frm) ⊢ ekWpBlk deps tp ab finalPost 14 [.int .w64 pbPtr] := by
  refine AtomSep.Entails.trans (by sep_perm)
    (elim_dropVecSlot m (pbPtr + 0x18#64) fun cap bufPtr lenWord h24 hcap63 hne _ => ?_)
  have h20 : pbPtr + 0x18#64 + 8#64 = pbPtr + 0x20#64 := by bv_omega
  have hAllocEq : ekL2Tail.allocas = ekL1Tail.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased ekL1Tail {}).2.2
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  by_cases hcap0 : cap = 0
  · subst hcap0
    simp only [↓reduceIte, beq_self_eq_true]
    refine wp_b20_ret deps ?_
    rw [hAllocEq]
    have hhdr := forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 0) bufPtr lenWord h24
    refine AtomSep.goal_bupd_trans _ (allocaRes ekL1Tail.allocas ab ∗
        (ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm)) _ ?_ ?_
    · refine AtomSep.Entails.trans (by sep_perm)
        (AtomSep.bupd_sep_pair AtomSep.Entails.rfl
          (AtomSep.Entails.trans (AtomSep.sepConj_mono hhdr AtomSep.Entails.rfl)
            (AtomSep.bupd_frame_r _ _)))
    · exact AtomSep.Entails.trans (AtomSep.sepConj_mono AtomSep.Entails.rfl hDone)
        (AtomSep.bupd_frame_l _ _)
  · have hbvNe : (BitVec.ofNat 64 cap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; exact hcap0 ((ofNat64_eq_zero_iff_of_lt hcap63).mp heq)
    simp only [hcap0, hbvNe, Bool.false_eq_true, ↓reduceIte]
    rw [h20]
    refine wp_b15_drop_ct1 deps pbPtr bufPtr cap pa sa hne
      (Frm := ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (pbPtr + 0x18#64 + 16#64) .full lenWord ∗ Frm)
      (by sep_perm) ?_
    rw [← h20]
    have hhdr := forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 cap) bufPtr lenWord h24
    refine AtomSep.goal_bupd_trans _ (ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm) _ ?_ hDone
    exact AtomSep.Entails.trans (by sep_perm)
      (AtomSep.Entails.trans (AtomSep.sepConj_mono hhdr AtomSep.Entails.rfl)
        (AtomSep.bupd_frame_r _ _))

private theorem wp_b19_drop_ct1 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {Frm : SepProp} (pbPtr : BitVec 64) (pa sa : Nat)
    (hDone : (ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm) ⊢ |==> finalPost []) :
    ((|==> allocaRes ekL1Tail.allocas ab) ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
      m.Heap pa sa ∗ Frm) ⊢ ekWpBlk deps tp ab finalPost 19 [.int .w64 pbPtr] := by
  refine AtomSep.Entails.trans (by sep_perm)
    (elim_dropVecSlot m (pbPtr + 0x18#64) fun cap bufPtr lenWord h24 hcap63 hne _ => ?_)
  have h20 : pbPtr + 0x18#64 + 8#64 = pbPtr + 0x20#64 := by bv_omega
  have hAllocEq : ekL2Tail.allocas = ekL1Tail.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased ekL1Tail {}).2.2
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  by_cases hcap0 : cap = 0
  · subst hcap0
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    refine wp_b20_ret deps ?_
    rw [hAllocEq]
    have hhdr := forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 0) bufPtr lenWord h24
    refine AtomSep.goal_bupd_trans _ (allocaRes ekL1Tail.allocas ab ∗
        (ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm)) _ ?_ ?_
    · refine AtomSep.Entails.trans (by sep_perm)
        (AtomSep.bupd_sep_pair AtomSep.Entails.rfl
          (AtomSep.Entails.trans (AtomSep.sepConj_mono hhdr AtomSep.Entails.rfl)
            (AtomSep.bupd_frame_r _ _)))
    · exact AtomSep.Entails.trans (AtomSep.sepConj_mono AtomSep.Entails.rfl hDone)
        (AtomSep.bupd_frame_l _ _)
  · have hbvNe : (BitVec.ofNat 64 cap != 0#64) = true := by
      rw [bne_iff_ne]
      intro heq; exact hcap0 ((ofNat64_eq_zero_iff_of_lt hcap63).mp heq)
    simp only [hcap0, hbvNe, ↓reduceIte]
    rw [h20]
    refine wp_b15_drop_ct1 deps pbPtr bufPtr cap pa sa hne
      (Frm := ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (pbPtr + 0x18#64 + 16#64) .full lenWord ∗ Frm)
      (by sep_perm) ?_
    rw [← h20]
    have hhdr := forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 cap) bufPtr lenWord h24
    refine AtomSep.goal_bupd_trans _ (ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm) _ ?_ hDone
    exact AtomSep.Entails.trans (by sep_perm)
      (AtomSep.Entails.trans (AtomSep.sepConj_mono hhdr AtomSep.Entails.rfl)
        (AtomSep.bupd_frame_r _ _))

private theorem wp_b12_drop_dk_ct1 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {Frm : SepProp} (pbPtr : BitVec 64) (pa sa : Nat)
    (hDone : (ptsToUninit pbPtr 0x30 ∗ m.Heap pa sa ∗ Frm) ⊢ |==> finalPost []) :
    ((|==> allocaRes ekL1Tail.allocas ab) ∗ DropVecSlot m pbPtr ∗
      DropVecSlot m (pbPtr + 0x18#64) ∗ m.Heap pa sa ∗ Frm) ⊢
      ekWpBlk deps tp ab finalPost 12 [.int .w64 pbPtr] := by
  refine AtomSep.Entails.trans (by sep_perm)
    (elim_dropVecSlot m pbPtr fun cap bufPtr lenWord h24 hcap63 hne _ => ?_)
  have hCont14 : ((|==> allocaRes ekL1Tail.allocas ab) ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (pbPtr + 8#64) .full bufPtr ∗
      ptsToU64 (pbPtr + 16#64) .full lenWord ∗
      DropVecSlot m (pbPtr + 0x18#64) ∗ m.Heap pa sa ∗ Frm) ⊢
      ekWpBlk deps tp ab finalPost 14 [.int .w64 pbPtr] := by
    refine AtomSep.Entails.trans (by sep_perm) (wp_b14_drop_ct1 deps pbPtr pa sa ?_)
    have hhdr := forget_vec_hdr24 pbPtr (BitVec.ofNat 64 cap) bufPtr lenWord h24
    have hmerge : ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 = ptsToUninit pbPtr 0x30 := by
      simpa using (AtomSep.ptsToUninit_split pbPtr 24 24 (by omega)).symm
    refine AtomSep.goal_bupd_trans _ (ptsToUninit pbPtr 0x30 ∗ m.Heap pa sa ∗ Frm) _ ?_ hDone
    refine AtomSep.Entails.trans (by sep_perm)
      (AtomSep.Entails.trans (AtomSep.sepConj_mono hhdr AtomSep.Entails.rfl)
        (AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _)
          (AtomSep.bupd_mono ?_)))
    have h1 : ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 ∗ m.Heap pa sa ∗ Frm ⊢
        (ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24) ∗ m.Heap pa sa ∗ Frm := by sep_perm
    exact AtomSep.Entails.trans h1 (by rw [hmerge]; exact AtomSep.Entails.rfl)
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  by_cases hcap0 : cap = 0
  · subst hcap0
    simp only [↓reduceIte, beq_self_eq_true]
    exact AtomSep.Entails.trans (by sep_perm) hCont14
  · have hbvNe : (BitVec.ofNat 64 cap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; exact hcap0 ((ofNat64_eq_zero_iff_of_lt hcap63).mp heq)
    simp only [hcap0, hbvNe, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    refine wpOps_call_dealloc_v5 deps bufPtr (BitVec.ofNat 64 cap) cap pa sa rfl hne
      (Frm := (|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (pbPtr + 8#64) .full bufPtr ∗
        ptsToU64 (pbPtr + 16#64) .full lenWord ∗
        DropVecSlot m (pbPtr + 0x18#64) ∗ Frm)
      (by sep_perm) ?_
    exact wpOps_nil_br_v5 (AtomSep.Entails.trans (by sep_perm) hCont14)

private theorem wp_b7_err {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {outPtr pbPtr : BitVec 64} {pb : V1State.Unchunked.EkSentCt1Received}
    {pa sa paLo saLo : Nat} {bs23 tail : List (BitVec 8)}
    (hErr : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hout : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hpb : pbPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hpa : paLo ≤ pa) (hsa : saLo ≤ sa)
    (h23 : bs23.length = 23) (htail : tail.length = 72) :
    ((|==> allocaRes ekL1Tail.allocas ab) ∗
      ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
      SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
      OptProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) .full pb.auth ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      m.Heap pa sa) ⊢
      ekWpBlk deps tp ab (fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x68 ∗
          m.Heap physAfter slotsAfter)
        7 [.int .w64 outPtr, .int .w64 pbPtr] := by
  have hpb30 : (pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 :=
    add_ofNat_bound hpb (off := 0x30) (sz := 0x30) (by omega)
  have hmergeAll :
      (ptsToUninit pbPtr 0x30 ∗ ptsToUninit (pbPtr + 0x30#64) 0x30 ∗ ptsToUninit (pbPtr + 0x60#64) 8) ⊢
      ptsToUninit pbPtr 0x68 := by
    have h1 : ptsToUninit pbPtr 0x30 ∗ ptsToUninit (pbPtr + 0x30#64) 0x30 = ptsToUninit pbPtr 0x60 := by
      simpa using (AtomSep.ptsToUninit_split pbPtr 0x30 0x30 (by omega)).symm
    have h2 : ptsToUninit pbPtr 0x60 ∗ ptsToUninit (pbPtr + 0x60#64) 8 = ptsToUninit pbPtr 0x68 := by
      simpa using (AtomSep.ptsToUninit_split pbPtr 0x60 8 (by omega)).symm
    have hperm : ptsToUninit pbPtr 0x30 ∗ ptsToUninit (pbPtr + 0x30#64) 0x30 ∗ ptsToUninit (pbPtr + 0x60#64) 8 ⊢
        (ptsToUninit pbPtr 0x30 ∗ ptsToUninit (pbPtr + 0x30#64) 0x30) ∗ ptsToUninit (pbPtr + 0x60#64) 8 := by
      sep_perm
    exact AtomSep.Entails.trans hperm (by rw [h1, h2]; exact AtomSep.Entails.rfl)
  cases hauth : pb.auth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    have hpull0 : ((|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
        SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
        (∃ₛ tailA : List (BitVec 8),
          ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tailA.length = 40⌝ ∗
          ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
        m.Heap pa sa) ⊢
        ∃ₛ tailA : List (BitVec 8),
          ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tailA.length = 40⌝ ∗
          ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
          (|==> allocaRes ekL1Tail.allocas ab) ∗
          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
          SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
          m.Heap pa sa := by
      have h1 : ∀ P Q R : SepProp, (P ∗ Q ∗ R) ⊢ Q ∗ P ∗ R := fun _ _ _ => by sep_perm
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (∃ₛ tailA : List (BitVec 8),
          ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tailA.length = 40⌝ ∗
          ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA) ∗
        ((|==> allocaRes ekL1Tail.allocas ab) ∗
          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
          SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
          m.Heap pa sa)) ?_
      rw [AtomSep.sepExists_sepConj_left]
      refine AtomSep.sepExists_elim fun tailA =>
        AtomSep.Entails.trans (by sep_perm) (AtomSep.sepExists_intro _ tailA)
    refine AtomSep.Entails.trans hpull0 (AtomSep.sepExists_elim fun tailA =>
      AtomSep.pure_sepConj_elim_left fun ⟨ha48, htailA⟩ => ?_)
    generalize hOut1 : ptsToUninit (outPtr + 8#64) 1 = out1
    dsimp only [ekWpBlk]
    prog_enter
    prog_steps_block
    -- Now at `.store .w8`: reclaim dk and ct1 into DropVecSlot!
    refine wpOps_bupd_store
      (P' := ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
        (|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToUninit outPtr 8 ∗ out1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa) ?_ ?_
    · have hdk := spqrByteVecOwn_to_dropVecSlot m pbPtr pb.dk
      have hct := spqrByteVecOwn_to_dropVecSlot m (pbPtr + 0x18#64) pb.ct1
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
         SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1) ∗
        (ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
         ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
         (|==> allocaRes ekL1Tail.allocas ab) ∗
         ptsToUninit outPtr 8 ∗ out1 ∗
         ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
         ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa)) ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_sep_pair hdk hct) AtomSep.Entails.rfl) ?_
      exact AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
    subst hOut1
    prog_steps_block
    have hcmn : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
    simp only [hcmn, ↓reduceIte]
    refine AtomSep.Entails.trans (by sep_perm) (wp_b12_drop_dk_ct1 deps pbPtr pa sa
      (Frm := ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
        ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ?_)
    have hfa := forget_optProtoAuth_none (pbPtr + 0x30#64) tailA ha48 htailA
    have hfe := forget_u64 (pbPtr + 0x60#64) pb.epoch
    have hpack := pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout h23 htail
    rw [hErr]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA) ∗
       ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ∗
      (ptsToUninit pbPtr 0x30 ∗
       (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
       m.Heap pa sa)) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.bupd_sep_pair hfa hfe) AtomSep.Entails.rfl) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine finish_budget_post hpa hsa ?_
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
      (ptsToUninit pbPtr 0x30 ∗ ptsToUninit (pbPtr + 0x30#64) 0x30 ∗ ptsToUninit (pbPtr + 0x60#64) 8) ∗
      m.Heap pa sa) ?_
    exact AtomSep.sepConj_mono hpack (AtomSep.sepConj_mono hmergeAll AtomSep.Entails.rfl)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    have h24rk : pbPtr + 0x30#64 + 0x18#64 = pbPtr + 0x48#64 := by bv_omega
    rw [h24rk]
    have hpull : ((|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
        SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
        (⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗
          SpqrByteVecOwn m.Block (pbPtr + 0x30#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (pbPtr + 0x48#64) .full a.macKey) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
        m.Heap pa sa) ⊢
        ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗
        SpqrByteVecOwn m.Block (pbPtr + 0x30#64) .full a.rootKey ∗
        SpqrByteVecOwn m.Block (pbPtr + 0x48#64) .full a.macKey ∗
        (|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
        SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
        m.Heap pa sa := by sep_perm
    refine AtomSep.Entails.trans hpull (AtomSep.pure_sepConj_elim_left fun _ => ?_)
    -- Open rootKey and macKey SpqrByteVecOwn cleanly without unfolding dk/ct1
    refine elim_spqrByteVecOwn m (pbPtr + 0x30#64) a.rootKey
      fun capRk bufRk hrk24 hrkLe hrk63 hrkNe hrkBnd => ?_
    refine AtomSep.Entails.trans (by sep_perm)
      (elim_spqrByteVecOwn m (pbPtr + 0x48#64) a.macKey
        fun capMk bufMk hmk24 hmkLe hmk63 hmkNe hmkBnd => ?_)
    generalize hOut1 : ptsToUninit (outPtr + 8#64) 1 = out1
    dsimp only [ekWpBlk]
    prog_enter
    prog_steps_block
    -- Reclaim dk, ct1, rootKey buf, macKey buf at `.store .w8`
    refine wpOps_bupd_store
      (P' := ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
        ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        (if capRk = 0 then emp else ptsToUninit bufRk capRk ∗ m.Block bufRk capRk) ∗
        ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
        ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
        (|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToUninit outPtr 8 ∗ out1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa) ?_ ?_
    · have hdk := spqrByteVecOwn_to_dropVecSlot m pbPtr pb.dk
      have hct := spqrByteVecOwn_to_dropVecSlot m (pbPtr + 0x18#64) pb.ct1
      have hrk := reclaim_ite_buf m bufRk a.rootKey capRk hrkLe (by omega)
      have hmk := reclaim_ite_buf m bufMk a.macKey capMk hmkLe (by omega)
      have h4 := AtomSep.bupd_sep_pair (AtomSep.bupd_sep_pair hdk hct) (AtomSep.bupd_sep_pair hrk hmk)
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        ((SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
          SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1) ∗
         ((if capRk = 0 then emp else
            ptsTo bufRk .full a.rootKey ∗
            ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
            m.Block bufRk capRk) ∗
          (if capMk = 0 then emp else
            ptsTo bufMk .full a.macKey ∗
            ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
            m.Block bufMk capMk))) ∗
        (ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
          ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
          ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
          ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          (|==> allocaRes ekL1Tail.allocas ab) ∗
          ptsToUninit outPtr 8 ∗ out1 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa)) ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono h4 AtomSep.Entails.rfl) ?_
      exact AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
    subst hOut1
    prog_steps_block
    have hneNiche : (BitVec.ofNat 64 capRk + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    simp only [hneNiche, Bool.false_eq_true, ↓reduceIte]
    -- Helper for B12 continuation after dropping rootKey and macKey
    have hCont12 : ((|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
        ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
        ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
        ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa) ⊢
        ekWpBlk deps tp ab (fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
            EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
              (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
            ptsToUninit pbPtr 0x68 ∗
            m.Heap physAfter slotsAfter)
          12 [.int .w64 pbPtr] := by
      refine AtomSep.Entails.trans (by sep_perm) (wp_b12_drop_dk_ct1 deps pbPtr pa sa
        (Frm := ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
          ptsToU8 (outPtr + 8#64) .full 0#8 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
          ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
          ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
          ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ?_)
      have hfrk := forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capRk) bufRk
        (BitVec.ofNat 64 a.rootKey.length) hrk24
      have hfmk := forget_vec_hdr24 (pbPtr + 0x48#64) (BitVec.ofNat 64 capMk) bufMk
        (BitVec.ofNat 64 a.macKey.length) hmk24
      have hfe := forget_u64 (pbPtr + 0x60#64) pb.epoch
      have h3 := AtomSep.bupd_sep_pair (AtomSep.bupd_sep_pair hfrk hfmk) hfe
      have hmerge30 : ptsToUninit (pbPtr + 0x30#64) 24 ∗ ptsToUninit (pbPtr + 0x48#64) 24 =
          ptsToUninit (pbPtr + 0x30#64) 0x30 := by
        have := (AtomSep.ptsToUninit_split (pbPtr + 0x30#64) 24 24 (by omega)).symm
        simpa [h24rk] using this
      have hpack := pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout h23 htail
      rw [hErr]
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (((ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
           ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
           ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length)) ∗
          (ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
           ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
           ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length))) ∗
         ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ∗
        (ptsToUninit pbPtr 0x30 ∗
         (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
         m.Heap pa sa)) ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono h3 AtomSep.Entails.rfl) ?_
      refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      refine finish_budget_post hpa hsa ?_
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
        (ptsToUninit pbPtr 0x30 ∗
         (ptsToUninit (pbPtr + 0x30#64) 24 ∗ ptsToUninit (pbPtr + 0x48#64) 24) ∗
         ptsToUninit (pbPtr + 0x60#64) 8) ∗
        m.Heap pa sa) ?_
      rw [hmerge30]
      exact AtomSep.sepConj_mono hpack (AtomSep.sepConj_mono hmergeAll AtomSep.Entails.rfl)
    -- Helper for B10 (drop macKey → B12)
    have hCont10 : ((|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
        ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
        ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
        ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa) ⊢
        ekWpBlk deps tp ab (fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
            EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
              (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
            ptsToUninit pbPtr 0x68 ∗
            m.Heap physAfter slotsAfter)
          10 [.int .w64 pbPtr] := by
      dsimp only [ekWpBlk]
      prog_enter
      prog_steps_block
      by_cases hmk0 : capMk = 0
      · subst hmk0
        simp only [↓reduceIte, beq_self_eq_true]
        exact AtomSep.Entails.trans (by sep_perm) hCont12
      · have hbvMk : (BitVec.ofNat 64 capMk == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq; exact hmk0 ((ofNat64_eq_zero_iff_of_lt hmk63).mp heq)
        simp only [hmk0, hbvMk, Bool.false_eq_true, ↓reduceIte]
        have h50 : pbPtr + 0x48#64 + 8#64 = pbPtr + 0x50#64 := by bv_omega
        rw [h50]
        prog_enter
        prog_steps_block
        refine wpOps_call_dealloc_v5 deps bufMk (BitVec.ofNat 64 capMk) capMk pa sa rfl hmkNe
          (Frm := (|==> allocaRes ekL1Tail.allocas ab) ∗
            ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
            ptsToU8 (outPtr + 8#64) .full 0#8 ∗
            ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
            ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
            ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
            ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
            ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
            ptsToU64 (pbPtr + 0x50#64) .full bufMk ∗
            ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
            DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
            ptsToU64 (pbPtr + 0x60#64) .full pb.epoch)
          (by sep_perm) ?_
        refine wpOps_nil_br_v5 ?_
        rw [← h50]
        exact AtomSep.Entails.trans (by sep_perm) hCont12
    -- Now in B8 (drop rootKey → B10)
    prog_enter
    prog_steps_block
    by_cases hrk0 : capRk = 0
    · subst hrk0
      simp only [↓reduceIte, beq_self_eq_true]
      exact AtomSep.Entails.trans (by sep_perm) hCont10
    · have hbvRk : (BitVec.ofNat 64 capRk == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; exact hrk0 ((ofNat64_eq_zero_iff_of_lt hrk63).mp heq)
      simp only [hrk0, hbvRk, Bool.false_eq_true, ↓reduceIte]
      have h38 : pbPtr + 0x30#64 + 8#64 = pbPtr + 0x38#64 := by bv_omega
      rw [h38]
      prog_enter
      prog_steps_block
      refine wpOps_call_dealloc_v5 deps bufRk (BitVec.ofNat 64 capRk) capRk pa sa rfl hrkNe
        (Frm := (|==> allocaRes ekL1Tail.allocas ab) ∗
          ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
          ptsToU8 (outPtr + 8#64) .full 0#8 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
          ptsToU64 (pbPtr + 0x38#64) .full bufRk ∗
          ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
          ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
          DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch)
        (by sep_perm) ?_
      refine wpOps_nil_br_v5 ?_
      rw [← h38]
      exact AtomSep.Entails.trans (by sep_perm) hCont10

private theorem wp_b17_auth_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {outPtr pbPtr : BitVec 64} {pb : V1State.Unchunked.EkSentCt1Received}
    {pa sa paLo saLo : Nat} {bs23 tail tailA : List (BitVec 8)}
    (hErr : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hout : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hpa : paLo ≤ pa) (hsa : saLo ≤ sa)
    (h23 : bs23.length = 23) (htail : tail.length = 72)
    (ha48 : (pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64) (htailA : tailA.length = 40) :
    ((|==> allocaRes ekL1Tail.allocas ab) ∗
      ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
      SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
      ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
      ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      m.Heap pa sa) ⊢
      ekWpBlk deps tp ab (fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x68 ∗
          m.Heap physAfter slotsAfter)
        17 [.int .w64 outPtr, .int .w64 pbPtr] := by
  -- Open pb.dk cleanly without unfolding ct1
  refine AtomSep.Entails.trans (by sep_perm)
    (elim_spqrByteVecOwn m pbPtr pb.dk fun capDk bufDk hdk24 hdkLe hdk63 hdkNe hdkBnd => ?_)
  generalize hOut1 : ptsToUninit (outPtr + 8#64) 1 = out1
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  -- Reclaim dk buf and ct1 into DropVecSlot at `.store .w8`
  refine wpOps_bupd_store
    (P' := ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      (if capDk = 0 then emp else ptsToUninit bufDk capDk ∗ m.Block bufDk capDk) ∗
      (|==> allocaRes ekL1Tail.allocas ab) ∗
      ptsToUninit outPtr 8 ∗ out1 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
      DropVecSlot m (pbPtr + 0x18#64) ∗
      ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
      ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      m.Heap pa sa) ?_ ?_
  · have hdk := reclaim_ite_buf m bufDk pb.dk capDk hdkLe (by omega)
    have hct := spqrByteVecOwn_to_dropVecSlot m (pbPtr + 0x18#64) pb.ct1
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ((if capDk = 0 then emp else
          ptsTo bufDk .full pb.dk ∗
          ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
          m.Block bufDk capDk) ∗
       SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1) ∗
      (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (pbPtr + 8#64) .full bufDk ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
        (|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToUninit outPtr 8 ∗ out1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
        m.Heap pa sa)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_sep_pair hdk hct) AtomSep.Entails.rfl) ?_
    exact AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
  subst hOut1
  prog_steps_block
  have hCont19 : ((|==> allocaRes ekL1Tail.allocas ab) ∗
      ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
      ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      DropVecSlot m (pbPtr + 0x18#64) ∗
      ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
      ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      m.Heap pa sa) ⊢
      ekWpBlk deps tp ab (fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x68 ∗
          m.Heap physAfter slotsAfter)
        19 [.int .w64 pbPtr] := by
    refine AtomSep.Entails.trans (by sep_perm) (wp_b19_drop_ct1 deps pbPtr pa sa
      (Frm := ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
        ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (pbPtr + 8#64) .full bufDk ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
        ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ?_)
    have hfdk := forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capDk) bufDk (BitVec.ofNat 64 pb.dk.length) hdk24
    have hfa := forget_optProtoAuth_none (pbPtr + 0x30#64) tailA ha48 htailA
    have hfe := forget_u64 (pbPtr + 0x60#64) pb.epoch
    have h3 := AtomSep.bupd_sep_pair (AtomSep.bupd_sep_pair hfdk hfa) hfe
    have hpack := pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout h23 htail
    have hmergeAll :
        (ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 ∗
         ptsToUninit (pbPtr + 0x30#64) 0x30 ∗ ptsToUninit (pbPtr + 0x60#64) 8) ⊢
        ptsToUninit pbPtr 0x68 := by
      have h1 : ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 = ptsToUninit pbPtr 0x30 := by
        simpa using (AtomSep.ptsToUninit_split pbPtr 24 24 (by omega)).symm
      have h2 : ptsToUninit pbPtr 0x30 ∗ ptsToUninit (pbPtr + 0x30#64) 0x30 = ptsToUninit pbPtr 0x60 := by
        simpa using (AtomSep.ptsToUninit_split pbPtr 0x30 0x30 (by omega)).symm
      have h3m : ptsToUninit pbPtr 0x60 ∗ ptsToUninit (pbPtr + 0x60#64) 8 = ptsToUninit pbPtr 0x68 := by
        simpa using (AtomSep.ptsToUninit_split pbPtr 0x60 8 (by omega)).symm
      have hperm : ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 ∗
          ptsToUninit (pbPtr + 0x30#64) 0x30 ∗ ptsToUninit (pbPtr + 0x60#64) 8 ⊢
          (((ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24) ∗
            ptsToUninit (pbPtr + 0x30#64) 0x30) ∗ ptsToUninit (pbPtr + 0x60#64) 8) := by sep_perm
      exact AtomSep.Entails.trans hperm (by rw [h1, h2, h3m]; exact AtomSep.Entails.rfl)
    rw [hErr]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (((ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
         ptsToU64 (pbPtr + 8#64) .full bufDk ∗
         ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length)) ∗
        (ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
         ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA)) ∗
       ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ∗
      (ptsToUninit (pbPtr + 0x18#64) 24 ∗
       (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
       m.Heap pa sa)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono h3 AtomSep.Entails.rfl) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine finish_budget_post hpa hsa ?_
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ∗
      (ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 ∗
       ptsToUninit (pbPtr + 0x30#64) 0x30 ∗ ptsToUninit (pbPtr + 0x60#64) 8) ∗
      m.Heap pa sa) ?_
    exact AtomSep.sepConj_mono hpack (AtomSep.sepConj_mono hmergeAll AtomSep.Entails.rfl)
  by_cases hdk0 : capDk = 0
  · subst hdk0
    simp only [↓reduceIte, beq_self_eq_true]
    exact AtomSep.Entails.trans (by sep_perm) hCont19
  · have hbvDk : (BitVec.ofNat 64 capDk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; exact hdk0 ((ofNat64_eq_zero_iff_of_lt hdk63).mp heq)
    simp only [hdk0, hbvDk, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    refine wpOps_call_dealloc_v5 deps bufDk (BitVec.ofNat 64 capDk) capDk pa sa rfl hdkNe
      (Frm := (|==> allocaRes ekL1Tail.allocas ab) ∗
        ptsToU64 outPtr .full (0xffffffffffffffff#64) ∗
        ptsToU8 (outPtr + 8#64) .full 0#8 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (pbPtr + 8#64) .full bufDk ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
        DropVecSlot m (pbPtr + 0x18#64) ∗
        ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch)
      (by sep_perm) ?_
    exact wpOps_nil_br_v5 (AtomSep.Entails.trans (by sep_perm) hCont19)

private theorem ekL1Tail_allocas_eq : ekL1Tail.allocas = [{ size := 96, align := 16 }] := by
  decide +kernel

private theorem reclaim_alloca96 (ab : AllocaId → BitVec 64)
    (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (q0 q1 q2 q3 q4 q5 : BitVec 128) :
    (ptsTo (ab 0) .full (leBytes128 q0) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 q1) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes128 q2) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q3) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 q4) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 q5)) ⊢
      |==> allocaRes ekL1Tail.allocas ab := by
  have hf : ∀ (a : BitVec 64) (q : BitVec 128),
      ptsTo a .full (leBytes128 q) ⊢ |==> ptsToUninit a 16 := fun a q => by
    have h := AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) a (leBytes128 q)
    simpa [length_leBytes128] using h
  have h6 := AtomSep.bupd_sep_pair
    (AtomSep.bupd_sep_pair (AtomSep.bupd_sep_pair (hf (ab 0) q0) (hf (ab 0 + 16#64) q1))
      (hf (ab 0 + 32#64) q2))
    (AtomSep.bupd_sep_pair (AtomSep.bupd_sep_pair (hf (ab 0 + 48#64) q3) (hf (ab 0 + 64#64) q4))
      (hf (ab 0 + 80#64) q5))
  have hm96 : (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) =
      ptsToUninit (ab 0) 96 := by
    have h1 : ptsToUninit (ab 0) 96 = ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 80 :=
      AtomSep.ptsToUninit_split (ab 0) 16 80 (by omega)
    have h2 : ptsToUninit (ab 0 + 16#64) 80 =
        ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 64 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 16#64) 16 64 (by omega)
      have ha : ab 0 + 16#64 + 16#64 = ab 0 + 32#64 := by bv_omega
      simpa [ha] using this
    have h3 : ptsToUninit (ab 0 + 32#64) 64 =
        ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 48 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 32#64) 16 48 (by omega)
      have ha : ab 0 + 32#64 + 16#64 = ab 0 + 48#64 := by bv_omega
      simpa [ha] using this
    have h4 : ptsToUninit (ab 0 + 48#64) 48 =
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 32 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 48#64) 16 32 (by omega)
      have ha : ab 0 + 48#64 + 16#64 = ab 0 + 64#64 := by bv_omega
      simpa [ha] using this
    have h5 : ptsToUninit (ab 0 + 64#64) 32 =
        ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 64#64) 16 16 (by omega)
      have ha : ab 0 + 64#64 + 16#64 = ab 0 + 80#64 := by bv_omega
      simpa [ha] using this
    rw [h1, h2, h3, h4, h5]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (ab 0) .full (leBytes128 q0) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 q1)) ∗
     ptsTo (ab 0 + 32#64) .full (leBytes128 q2)) ∗
    ((ptsTo (ab 0 + 48#64) .full (leBytes128 q3) ∗ ptsTo (ab 0 + 64#64) .full (leBytes128 q4)) ∗
     ptsTo (ab 0 + 80#64) .full (leBytes128 q5))) ?_
  refine AtomSep.Entails.trans h6 (AtomSep.bupd_mono ?_)
  rw [ekL1Tail_allocas_eq]
  dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
    ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
    ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16) ?_
  rw [hm96]
  exact AtomSep.pure_sepConj_intro_left hab96 (by sep_perm)

private theorem forget_all_pb_hdrs (pbPtr : BitVec 64)
    (c0 b0 l0 c1 b1 l1 c2 b2 l2 c3 b3 l3 ep : BitVec 64)
    (h0 : pbPtr.toNat + 24 ≤ 2 ^ 64)
    (h1 : (pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64)
    (h2 : (pbPtr + 0x30#64).toNat + 24 ≤ 2 ^ 64)
    (h3 : (pbPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 pbPtr .full c0 ∗ ptsToU64 (pbPtr + 8#64) .full b0 ∗ ptsToU64 (pbPtr + 16#64) .full l0 ∗
      ptsToU64 (pbPtr + 0x18#64) .full c1 ∗ ptsToU64 (pbPtr + 0x18#64 + 8#64) .full b1 ∗
      ptsToU64 (pbPtr + 0x18#64 + 16#64) .full l1 ∗
      ptsToU64 (pbPtr + 0x30#64) .full c2 ∗ ptsToU64 (pbPtr + 0x30#64 + 8#64) .full b2 ∗
      ptsToU64 (pbPtr + 0x30#64 + 16#64) .full l2 ∗
      ptsToU64 (pbPtr + 0x48#64) .full c3 ∗ ptsToU64 (pbPtr + 0x48#64 + 8#64) .full b3 ∗
      ptsToU64 (pbPtr + 0x48#64 + 16#64) .full l3 ∗
      ptsToU64 (pbPtr + 0x60#64) .full ep) ⊢ |==> ptsToUninit pbPtr 0x68 := by
  have hf0 := forget_vec_hdr24 pbPtr c0 b0 l0 h0
  have hf1 := forget_vec_hdr24 (pbPtr + 0x18#64) c1 b1 l1 h1
  have hf2 := forget_vec_hdr24 (pbPtr + 0x30#64) c2 b2 l2 h2
  have hf3 := forget_vec_hdr24 (pbPtr + 0x48#64) c3 b3 l3 h3
  have hf4 := forget_u64 (pbPtr + 0x60#64) ep
  have h5 := AtomSep.bupd_sep_pair
    (AtomSep.bupd_sep_pair (AtomSep.bupd_sep_pair hf0 hf1) (AtomSep.bupd_sep_pair hf2 hf3)) hf4
  have hm : (ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 ∗
      ptsToUninit (pbPtr + 0x30#64) 24 ∗ ptsToUninit (pbPtr + 0x48#64) 24 ∗
      ptsToUninit (pbPtr + 0x60#64) 8) = ptsToUninit pbPtr 0x68 := by
    have m1 : ptsToUninit pbPtr 0x68 = ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 80 :=
      AtomSep.ptsToUninit_split pbPtr 24 80 (by omega)
    have m2 : ptsToUninit (pbPtr + 0x18#64) 80 =
        ptsToUninit (pbPtr + 0x18#64) 24 ∗ ptsToUninit (pbPtr + 0x30#64) 56 := by
      have := AtomSep.ptsToUninit_split (pbPtr + 0x18#64) 24 56 (by omega)
      have ha : pbPtr + 0x18#64 + 24#64 = pbPtr + 0x30#64 := by bv_omega
      simpa [ha] using this
    have m3 : ptsToUninit (pbPtr + 0x30#64) 56 =
        ptsToUninit (pbPtr + 0x30#64) 24 ∗ ptsToUninit (pbPtr + 0x48#64) 32 := by
      have := AtomSep.ptsToUninit_split (pbPtr + 0x30#64) 24 32 (by omega)
      have ha : pbPtr + 0x30#64 + 24#64 = pbPtr + 0x48#64 := by bv_omega
      simpa [ha] using this
    have m4 : ptsToUninit (pbPtr + 0x48#64) 32 =
        ptsToUninit (pbPtr + 0x48#64) 24 ∗ ptsToUninit (pbPtr + 0x60#64) 8 := by
      have := AtomSep.ptsToUninit_split (pbPtr + 0x48#64) 24 8 (by omega)
      have ha : pbPtr + 0x48#64 + 24#64 = pbPtr + 0x60#64 := by bv_omega
      simpa [ha] using this
    rw [m1, m2, m3, m4]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    (((ptsToU64 pbPtr .full c0 ∗ ptsToU64 (pbPtr + 8#64) .full b0 ∗ ptsToU64 (pbPtr + 16#64) .full l0) ∗
      (ptsToU64 (pbPtr + 0x18#64) .full c1 ∗ ptsToU64 (pbPtr + 0x18#64 + 8#64) .full b1 ∗
       ptsToU64 (pbPtr + 0x18#64 + 16#64) .full l1)) ∗
     ((ptsToU64 (pbPtr + 0x30#64) .full c2 ∗ ptsToU64 (pbPtr + 0x30#64 + 8#64) .full b2 ∗
       ptsToU64 (pbPtr + 0x30#64 + 16#64) .full l2) ∗
      (ptsToU64 (pbPtr + 0x48#64) .full c3 ∗ ptsToU64 (pbPtr + 0x48#64 + 8#64) .full b3 ∗
       ptsToU64 (pbPtr + 0x48#64 + 16#64) .full l3))) ∗
    ptsToU64 (pbPtr + 0x60#64) .full ep) ?_
  refine AtomSep.Entails.trans h5 (AtomSep.bupd_mono ?_)
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    ptsToUninit pbPtr 24 ∗ ptsToUninit (pbPtr + 0x18#64) 24 ∗
    ptsToUninit (pbPtr + 0x30#64) 24 ∗ ptsToUninit (pbPtr + 0x48#64) 24 ∗
    ptsToUninit (pbPtr + 0x60#64) 8) ?_
  rw [hm]; exact AtomSep.Entails.rfl

private theorem wp_b5_drop_mk {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {Frm : SepProp} (pbPtr bufMk : BitVec 64) (capMk pa1 sa1 : Nat)
    (hmk63 : capMk < 2 ^ 63) (hmkNe : bufMk ≠ 0#64)
    (hDone : (ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗ m.Heap pa1 sa1 ∗ Frm) ⊢
        |==> finalPost []) :
    (allocaRes ekL1Tail.allocas ab ∗
      ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
      (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
      m.Heap pa1 sa1 ∗ Frm) ⊢
      ekWpBlk deps tp ab finalPost 5 [.int .w64 pbPtr] := by
  have hAllocEq : ekL2Tail.allocas = ekL1Tail.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased ekL1Tail {}).2.2
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  by_cases hmk0 : capMk = 0
  · subst hmk0
    simp only [↓reduceIte, beq_self_eq_true]
    refine wp_b20_ret deps ?_
    rw [hAllocEq]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      allocaRes ekL1Tail.allocas ab ∗
      (ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗ m.Heap pa1 sa1 ∗ Frm)) ?_
    exact AtomSep.Entails.trans (AtomSep.sepConj_mono AtomSep.Entails.rfl hDone)
      (AtomSep.bupd_frame_l _ _)
  · have hbvMk : (BitVec.ofNat 64 capMk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; exact hmk0 ((ofNat64_eq_zero_iff_of_lt hmk63).mp heq)
    simp only [hmk0, hbvMk, Bool.false_eq_true, ↓reduceIte]
    have h50 : pbPtr + 0x48#64 + 8#64 = pbPtr + 0x50#64 := by bv_omega
    rw [h50]
    prog_enter
    prog_steps_block
    prog_enter
    prog_steps_block
    refine wpTerm_tailCall_dealloc_v5 deps bufMk (BitVec.ofNat 64 capMk) capMk pa1 sa1 rfl hmkNe
      (Frm := ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x50#64) .full bufMk ∗ Frm) ?_ ?_
    · refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        allocaRes ekL1Tail.allocas ab ∗
        ((ptsToUninit bufMk capMk ∗ m.Block bufMk capMk ∗ m.Heap pa1 sa1) ∗
          (ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
            ptsToU64 (pbPtr + 0x50#64) .full bufMk ∗ Frm))) ?_
      exact AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro _) AtomSep.Entails.rfl)
        (by sep_perm)
    · rw [← h50]
      exact AtomSep.Entails.trans (by sep_perm) hDone

private theorem wp_b4_drop_rk {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {finalPost : List Val → SepProp}
    {Frm : SepProp} (pbPtr bufRk : BitVec 64) (capRk pa1 sa1 : Nat)
    (hrkNe : bufRk ≠ 0#64)
    (hCont5 : (ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗ m.Heap pa1 sa1 ∗ Frm) ⊢
      ekWpBlk deps tp ab finalPost 5 [.int .w64 pbPtr]) :
    (ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
      ptsToUninit bufRk capRk ∗ m.Block bufRk capRk ∗ m.Heap pa1 sa1 ∗ Frm) ⊢
      ekWpBlk deps tp ab finalPost 4 [.int .w64 pbPtr, .int .w64 (BitVec.ofNat 64 capRk)] := by
  have h38 : pbPtr + 0x30#64 + 8#64 = pbPtr + 0x38#64 := by bv_omega
  rw [h38]
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  refine wpOps_call_dealloc_v5 deps bufRk (BitVec.ofNat 64 capRk) capRk pa1 sa1 rfl hrkNe
    (Frm := ptsToU64 (pbPtr + 0x38#64) .full bufRk ∗ Frm) (by sep_perm) ?_
  refine wpOps_nil_br_v5 ?_
  rw [← h38]
  exact AtomSep.Entails.trans (by sep_perm) hCont5

private theorem wp_b3_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {outPtr pbPtr : BitVec 64} {pb : V1State.Unchunked.EkSentCt1Received}
    {a : ProtoAuthenticator} {pa sa paLo saLo : Nat}
    {capDk : Nat} {bufDk : BitVec 64} {capCt1 : Nat} {bufCt1 : BitVec 64}
    {capRk : Nat} {bufRk : BitVec 64} {capMk : Nat} {bufMk : BitVec 64}
    (hOkRes : EkSentCt1Received.from_pb (spqrAuthApi F) pb =
      .ok { epoch := pb.epoch, auth := Authenticator.fromPb a, dk := pb.dk, ct1 := pb.ct1 })
    (hout : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hpa : deps.authPhysNeed a ≤ pa) (hsa : deps.authSlotsNeed a ≤ sa)
    (hpaLo : paLo ≤ pa - deps.authPhysNeed a) (hsaLo : saLo ≤ sa - deps.authSlotsNeed a)
    (hrMax : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmMax : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hdk24 : pbPtr.toNat + 24 ≤ 2 ^ 64) (hdkLe : pb.dk.length ≤ capDk)
    (hdk63 : capDk < 2 ^ 63) (hdkNe : bufDk ≠ 0#64) (hdkBnd : bufDk.toNat + capDk ≤ 2 ^ 64)
    (hct24 : (pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64) (hctLe : pb.ct1.length ≤ capCt1)
    (hct63 : capCt1 < 2 ^ 63) (hctNe : bufCt1 ≠ 0#64) (hctBnd : bufCt1.toNat + capCt1 ≤ 2 ^ 64)
    (ha48 : (pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64)
    (hrk24 : (pbPtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hrkLe : a.rootKey.length ≤ capRk)
    (hrk63 : capRk < 2 ^ 63) (hrkNe : bufRk ≠ 0#64) (hrkBnd : bufRk.toNat + capRk ≤ 2 ^ 64)
    (hmk24 : (pbPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64) (hmkLe : a.macKey.length ≤ capMk)
    (hmk63 : capMk < 2 ^ 63) (hmkNe : bufMk ≠ 0#64) (hmkBnd : bufMk.toNat + capMk ≤ 2 ^ 64) :
    (allocaRes ekL1Tail.allocas ab ∗
      ptsToUninit outPtr 0x68 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      (if capDk = 0 then emp else
        ptsTo bufDk .full pb.dk ∗
        ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
        m.Block bufDk capDk) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      (if capCt1 = 0 then emp else
        ptsTo bufCt1 .full pb.ct1 ∗
        ptsToUninit (bufCt1 + BitVec.ofNat 64 pb.ct1.length) (capCt1 - pb.ct1.length) ∗
        m.Block bufCt1 capCt1) ∗
      ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
      ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else
        ptsTo bufRk .full a.rootKey ∗
        ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block bufRk capRk) ∗
      ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
      ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else
        ptsTo bufMk .full a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block bufMk capMk) ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      m.Heap pa sa) ⊢
      ekWpBlk deps tp ab (fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x68 ∗
          m.Heap physAfter slotsAfter)
        3 [.int .w64 outPtr, .int .w64 (pbPtr + 0x30#64), .int .w64 pbPtr,
           .int .w64 (BitVec.ofNat 64 capRk)] := by
  -- 1. Extract alloca bounds and split 96B alloca into [48, 16, 8, 16, 8]
  rw [ekL1Tail_allocas_eq]
  dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux]
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hab96 => ?_
  have habSplit : ptsToUninit (ab 0) 96 =
      (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 16 ∗
       ptsToUninit (ab 0 + 88#64) 8) := by
    have s1 : ptsToUninit (ab 0) 96 = ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 48 :=
      AtomSep.ptsToUninit_split (ab 0) 48 48 (by omega)
    have s2 : ptsToUninit (ab 0 + 48#64) 48 =
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 32 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 48#64) 16 32 (by omega)
      have ha : ab 0 + 48#64 + 16#64 = ab 0 + 64#64 := by bv_omega
      simpa [ha] using this
    have s3 : ptsToUninit (ab 0 + 64#64) 32 =
        ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 24 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 64#64) 8 24 (by omega)
      have ha : ab 0 + 64#64 + 8#64 = ab 0 + 72#64 := by bv_omega
      simpa [ha] using this
    have s4 : ptsToUninit (ab 0 + 72#64) 24 =
        ptsToUninit (ab 0 + 72#64) 16 ∗ ptsToUninit (ab 0 + 88#64) 8 := by
      have := AtomSep.ptsToUninit_split (ab 0 + 72#64) 16 8 (by omega)
      have ha : ab 0 + 72#64 + 16#64 = ab 0 + 88#64 := by bv_omega
      simpa [ha] using this
    rw [s1, s2, s3, s4]
  rw [habSplit]
  -- 2. Prepare half-split of ProtoAuthenticatorOwn for auth_from_pb call
  have h24rk : pbPtr + 0x30#64 + 24#64 = pbPtr + 0x48#64 := by bv_omega
  have hPrep := prepare_auth_half_split m (pbPtr + 0x30#64) a capRk bufRk capMk bufMk
    ha48 hrk24 hrkLe hrk63 hrkNe hrkBnd (by rw [h24rk]; exact hmk24) hmkLe hmk63 hmkNe hmkBnd
  rw [h24rk] at hPrep
  -- Hide dk/ct1 buffers and retained auth half so prog_steps_block has a compact LHS
  set dkBuf : SepProp :=
    if capDk = 0 then emp else
      ptsTo bufDk .full pb.dk ∗
      ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
      m.Block bufDk capDk
  set ct1Buf : SepProp :=
    if capCt1 = 0 then emp else
      ptsTo bufCt1 .full pb.ct1 ∗
      ptsToUninit (bufCt1 + BitVec.ofNat 64 pb.ct1.length) (capCt1 - pb.ct1.length) ∗
      m.Block bufCt1 capCt1
  set retainedAuth : SepProp :=
    (ptsToU64 (pbPtr + 0x30#64) dqHalf (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (pbPtr + 0x30#64 + 8#64) dqHalf bufRk ∗
      ptsToU64 (pbPtr + 0x30#64 + 16#64) dqHalf (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else
        ptsTo bufRk dqHalf a.rootKey ∗
        ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block bufRk capRk)) ∗
    (ptsToU64 (pbPtr + 0x48#64) dqHalf (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x48#64 + 8#64) dqHalf bufMk ∗
      ptsToU64 (pbPtr + 0x48#64 + 16#64) dqHalf (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else
        ptsTo bufMk dqHalf a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block bufMk capMk))
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
      ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else
        ptsTo bufRk .full a.rootKey ∗
        ptsToUninit (bufRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block bufRk capRk) ∗
      ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
      ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else
        ptsTo bufMk .full a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block bufMk capMk)) ∗
    (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 16 ∗
      ptsToUninit (ab 0 + 88#64) 8 ∗
      ptsToUninit outPtr 0x68 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗ dkBuf ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗ ct1Buf ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap pa sa)) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hPrep AtomSep.Entails.rfl) ?_
  -- 3. Enter B3 and step to Op.call 0 1 (auth_from_pb)
  dsimp only [ekWpBlk]
  prog_enter
  prog_steps_block
  refine wpOps_call_auth_v5 deps (ab 0) (pbPtr + 0x30#64) a pa sa rfl hrMax hmMax
    (by omega) ha48 hpa hsa
    (Frm := retainedAuth ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 72#64) 16 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
      ptsToUninit outPtr 0x68 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗ dkBuf ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗ ct1Buf ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch)
    (by sep_perm) ?_
  intro _ret0 pa1 sa1 hpa1 hsa1
  -- 4. Open AuthenticatorOwn at (ab 0) and combine u64 pairs into w128 for the copy
  dsimp only [AuthenticatorOwn]
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  rw [AtomSep.sepConj_assoc]
  refine elim_spqrByteVecOwn m (ab 0) (Authenticator.fromPb a).rootKey
    fun capOrk bufOrk _ horkLe hork63 horkNe horkBnd => ?_
  refine AtomSep.Entails.trans (by sep_perm)
    (elim_spqrByteVecOwn m (ab 0 + 0x18#64) (Authenticator.fromPb a).macKey
      fun capOmk bufOmk _ homkLe homk63 homkNe homkBnd => ?_)
  set orkBuf : SepProp :=
    if capOrk = 0 then emp else
      ptsTo bufOrk .full (Authenticator.fromPb a).rootKey ∗
      ptsToUninit (bufOrk + BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length)
        (capOrk - (Authenticator.fromPb a).rootKey.length) ∗
      m.Block bufOrk capOrk
  set omkBuf : SepProp :=
    if capOmk = 0 then emp else
      ptsTo bufOmk .full (Authenticator.fromPb a).macKey ∗
      ptsToUninit (bufOmk + BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length)
        (capOmk - (Authenticator.fromPb a).macKey.length) ∗
      m.Block bufOmk capOmk
  -- Split outPtr 0x68 into 6×16 + 8
  have houtSplit : ptsToUninit outPtr 0x68 =
      (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 0x10#64) 16 ∗
       ptsToUninit (outPtr + 0x20#64) 16 ∗ ptsToUninit (outPtr + 0x30#64) 16 ∗
       ptsToUninit (outPtr + 0x40#64) 16 ∗ ptsToUninit (outPtr + 0x50#64) 16 ∗
       ptsToUninit (outPtr + 0x60#64) 8) := by
    have s1 : ptsToUninit outPtr 0x68 = ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 0x10#64) 88 :=
      AtomSep.ptsToUninit_split outPtr 16 88 (by omega)
    have s2 : ptsToUninit (outPtr + 0x10#64) 88 =
        ptsToUninit (outPtr + 0x10#64) 16 ∗ ptsToUninit (outPtr + 0x20#64) 72 := by
      have := AtomSep.ptsToUninit_split (outPtr + 0x10#64) 16 72 (by omega)
      have ha : outPtr + 0x10#64 + 16#64 = outPtr + 0x20#64 := by bv_omega
      simpa [ha] using this
    have s3 : ptsToUninit (outPtr + 0x20#64) 72 =
        ptsToUninit (outPtr + 0x20#64) 16 ∗ ptsToUninit (outPtr + 0x30#64) 56 := by
      have := AtomSep.ptsToUninit_split (outPtr + 0x20#64) 16 56 (by omega)
      have ha : outPtr + 0x20#64 + 16#64 = outPtr + 0x30#64 := by bv_omega
      simpa [ha] using this
    have s4 : ptsToUninit (outPtr + 0x30#64) 56 =
        ptsToUninit (outPtr + 0x30#64) 16 ∗ ptsToUninit (outPtr + 0x40#64) 40 := by
      have := AtomSep.ptsToUninit_split (outPtr + 0x30#64) 16 40 (by omega)
      have ha : outPtr + 0x30#64 + 16#64 = outPtr + 0x40#64 := by bv_omega
      simpa [ha] using this
    have s5 : ptsToUninit (outPtr + 0x40#64) 40 =
        ptsToUninit (outPtr + 0x40#64) 16 ∗ ptsToUninit (outPtr + 0x50#64) 24 := by
      have := AtomSep.ptsToUninit_split (outPtr + 0x40#64) 16 24 (by omega)
      have ha : outPtr + 0x40#64 + 16#64 = outPtr + 0x50#64 := by bv_omega
      simpa [ha] using this
    have s6 : ptsToUninit (outPtr + 0x50#64) 24 =
        ptsToUninit (outPtr + 0x50#64) 16 ∗ ptsToUninit (outPtr + 0x60#64) 8 := by
      have := AtomSep.ptsToUninit_split (outPtr + 0x50#64) 16 8 (by omega)
      have ha : outPtr + 0x50#64 + 16#64 = outPtr + 0x60#64 := by bv_omega
      simpa [ha] using this
    rw [s1, s2, s3, s4, s5, s6]
  rw [houtSplit]
  -- Pair u64s into w128s at ab 0 + 0, ab 0 + 16, ab 0 + 32, pbPtr + 0, pbPtr + 0x18
  have ha16_8 : ab 0 + 16#64 + 8#64 = ab 0 + 0x18#64 := by bv_omega
  have ha24_8 : ab 0 + 0x18#64 + 8#64 = ab 0 + 32#64 := by bv_omega
  have ha24_16 : ab 0 + 0x18#64 + 16#64 = ab 0 + 32#64 + 8#64 := by bv_omega
  rw [ha24_8, ha24_16]
  set qA0 : BitVec 128 := bufOrk ++ BitVec.ofNat 64 capOrk
  set qA1 : BitVec 128 :=
    BitVec.ofNat 64 capOmk ++ BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length
  set qA2 : BitVec 128 :=
    BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length ++ bufOmk
  set qDk : BitVec 128 := bufDk ++ BitVec.ofNat 64 capDk
  set qCt1 : BitVec 128 := bufCt1 ++ BitVec.ofNat 64 capCt1
  have hPairA0 := (split_ptsTo128 (ab 0) bufOrk (BitVec.ofNat 64 capOrk)).symm
  have hPairA1 : (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) ∗
      ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 capOmk)) =
      ptsTo (ab 0 + 16#64) .full (leBytes128 qA1) := by
    rw [← ha16_8]; exact (split_ptsTo128 (ab 0 + 16#64) _ _).symm
  have hPairA2 := (split_ptsTo128 (ab 0 + 32#64)
    (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length) bufOmk).symm
  have hPairDk := (split_ptsTo128 pbPtr bufDk (BitVec.ofNat 64 capDk)).symm
  have hPairCt1 := (split_ptsTo128 (pbPtr + 0x18#64) bufCt1 (BitVec.ofNat 64 capCt1)).symm
  -- Group into w128s before stepping B3 copy sequence
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 capOrk) ∗ ptsToU64 (ab 0 + 8#64) .full bufOrk) ∗
    (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) ∗
      ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 capOmk)) ∗
    (ptsToU64 (ab 0 + 32#64) .full bufOmk ∗
      ptsToU64 (ab 0 + 32#64 + 8#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length)) ∗
    (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗ ptsToU64 (pbPtr + 8#64) .full bufDk) ∗
    (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1) ∗
    ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
    ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
    ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
    ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
    ptsToUninit (ab 0 + 72#64) 16 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
    ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 0x10#64) 16 ∗
    ptsToUninit (outPtr + 0x20#64) 16 ∗ ptsToUninit (outPtr + 0x30#64) 16 ∗
    ptsToUninit (outPtr + 0x40#64) 16 ∗ ptsToUninit (outPtr + 0x50#64) 16 ∗
    ptsToUninit (outPtr + 0x60#64) 8 ∗
    (orkBuf ∗ omkBuf ∗ dkBuf ∗ ct1Buf ∗
      ProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) dqHalf a ∗ retainedAuth ∗
      m.Heap pa1 sa1)) ?_
  rw [hPairA0, hPairA1, hPairA2, hPairDk, hPairCt1]
  -- Hide static frame as an opaque variable so prog_steps_block never unfolds it
  generalize hB3Frm : (orkBuf ∗ omkBuf ∗ dkBuf ∗ ct1Buf ∗
      ProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) dqHalf a ∗ retainedAuth ∗
      m.Heap pa1 sa1) = b3Frm
  -- Step exact first 27 ops of B3 copy (stops right before loading ab 0 + 64 as w128)
  prog_steps_block 27
  dsimp only [Val.encodeLE]
  -- Re-pair ab 0 + 64..96 from [8, 16, 8] to [16, 16] for the two w128 loads
  have hSplitCt1Ab := split_ptsTo128 (ab 0 + 72#64) bufCt1 (BitVec.ofNat 64 capCt1)
  have hab64_8 : ab 0 + 64#64 + 8#64 = ab 0 + 72#64 := by bv_omega
  have hab72_8 : ab 0 + 72#64 + 8#64 = ab 0 + 80#64 := by bv_omega
  have hab80_8 : ab 0 + 80#64 + 8#64 = ab 0 + 88#64 := by bv_omega
  rw [hSplitCt1Ab, hab72_8]
  set qM1 : BitVec 128 := BitVec.ofNat 64 capCt1 ++ BitVec.ofNat 64 pb.dk.length
  set qM2 : BitVec 128 := BitVec.ofNat 64 pb.ct1.length ++ bufCt1
  have hPairM1 : (ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capCt1)) =
      ptsTo (ab 0 + 64#64) .full (leBytes128 qM1) := by
    rw [← hab64_8]; exact (split_ptsTo128 (ab 0 + 64#64) _ _).symm
  have hPairM2 : (ptsToU64 (ab 0 + 80#64) .full bufCt1 ∗
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pb.ct1.length)) =
      ptsTo (ab 0 + 80#64) .full (leBytes128 qM2) := by
    rw [← hab80_8]; exact (split_ptsTo128 (ab 0 + 80#64) _ _).symm
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capCt1)) ∗
    (ptsToU64 (ab 0 + 80#64) .full bufCt1 ∗
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pb.ct1.length)) ∗
    ptsTo (ab 0) .full (leBytes128 qA0) ∗
    ptsTo (ab 0 + 16#64) .full (leBytes128 qA1) ∗
    ptsTo (ab 0 + 32#64) .full (leBytes128 qA2) ∗
    ptsTo (ab 0 + 48#64) .full (leBytes128 qDk) ∗
    ptsTo pbPtr .full (leBytes128 qDk) ∗
    ptsTo (pbPtr + 0x18#64) .full (leBytes128 qCt1) ∗
    ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
    ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
    ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
    ptsTo outPtr .full (leBytes128 qA0) ∗
    ptsTo (outPtr + 0x10#64) .full (leBytes128 qA1) ∗
    ptsToUninit (outPtr + 0x20#64) 16 ∗ ptsToUninit (outPtr + 0x30#64) 16 ∗
    ptsToUninit (outPtr + 0x40#64) 16 ∗ ptsToUninit (outPtr + 0x50#64) 16 ∗
    ptsToU64 (outPtr + 0x60#64) .full pb.epoch ∗ b3Frm) ?_
  rw [hPairM1, hPairM2]
  -- Step next 10 chunks of B3 copy (stops right at final `.store .w128` to outPtr + 0x50)
  prog_steps_block 10
  dsimp only [Val.encodeLE, Val.as128]
  -- 5. At the final `.store .w128 (outPtr + 0x50)`, run BOTH rejoin_auth_half_reclaim AND reclaim_alloca96!
  have hRej := rejoin_auth_half_reclaim m (pbPtr + 0x30#64) a capRk bufRk capMk bufMk
    hrkLe hrk63 hrkBnd hmkLe hmk63 hmkBnd
  rw [h24rk] at hRej
  have hRec := reclaim_alloca96 ab hab96 qA0 qA1 qA2 qDk qM1 qM2
  refine wpOps_bupd_store
    (P' := allocaRes ekL1Tail.allocas ab ∗
      ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
      ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else ptsToUninit bufRk capRk ∗ m.Block bufRk capRk) ∗
      ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
      ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
      ptsTo pbPtr .full (leBytes128 qDk) ∗
      ptsTo (pbPtr + 0x18#64) .full (leBytes128 qCt1) ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      ptsTo outPtr .full (leBytes128 qA0) ∗
      ptsTo (outPtr + 0x10#64) .full (leBytes128 qA1) ∗
      ptsTo (outPtr + 0x20#64) .full (leBytes128 qA2) ∗
      ptsTo (outPtr + 0x30#64) .full (leBytes128 qDk) ∗
      ptsTo (outPtr + 0x40#64) .full (leBytes128 qM1) ∗ ptsToUninit (outPtr + 0x50#64) 16 ∗
      ptsToU64 (outPtr + 0x60#64) .full pb.epoch ∗
      orkBuf ∗ omkBuf ∗ dkBuf ∗ ct1Buf ∗ m.Heap pa1 sa1) ?_ ?_
  · subst hB3Frm
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ((ptsTo (ab 0) .full (leBytes128 qA0) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 qA1) ∗
        ptsTo (ab 0 + 32#64) .full (leBytes128 qA2) ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 qDk) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes128 qM1) ∗ ptsTo (ab 0 + 80#64) .full (leBytes128 qM2)) ∗
       (ProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) dqHalf a ∗ retainedAuth)) ∗
      (ptsTo pbPtr .full (leBytes128 qDk) ∗
        ptsTo (pbPtr + 0x18#64) .full (leBytes128 qCt1) ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
        ptsTo outPtr .full (leBytes128 qA0) ∗
        ptsTo (outPtr + 0x10#64) .full (leBytes128 qA1) ∗
        ptsTo (outPtr + 0x20#64) .full (leBytes128 qA2) ∗
        ptsTo (outPtr + 0x30#64) .full (leBytes128 qDk) ∗
        ptsTo (outPtr + 0x40#64) .full (leBytes128 qM1) ∗ ptsToUninit (outPtr + 0x50#64) 16 ∗
        ptsToU64 (outPtr + 0x60#64) .full pb.epoch ∗
        orkBuf ∗ omkBuf ∗ dkBuf ∗ ct1Buf ∗ m.Heap pa1 sa1)) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.bupd_sep_pair hRec hRej) AtomSep.Entails.rfl) ?_
    exact AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as128]
  -- 6. Pack outPtr into EkSentCt1ReceivedResultOwn and unpack pbPtr w128s back to u64s
  have hOutPack : (ptsTo outPtr .full (leBytes128 qA0) ∗
      ptsTo (outPtr + 0x10#64) .full (leBytes128 qA1) ∗
      ptsTo (outPtr + 0x20#64) .full (leBytes128 qA2) ∗
      ptsTo (outPtr + 0x30#64) .full (leBytes128 qDk) ∗
      ptsTo (outPtr + 0x40#64) .full (leBytes128 qM1) ∗
      ptsTo (outPtr + 0x50#64) .full (leBytes128 qM2) ∗
      ptsToU64 (outPtr + 0x60#64) .full pb.epoch ∗
      orkBuf ∗ omkBuf ∗ dkBuf ∗ ct1Buf) ⊢
      EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
        (EkSentCt1Received.from_pb (spqrAuthApi F) pb) := by
    rw [hOkRes]
    dsimp only [EkSentCt1ReceivedResultOwn, UnchunkedEkSentCt1ReceivedOwn, spqrAuthApi]
    rw [split_ptsTo128 outPtr, split_ptsTo128 (outPtr + 0x10#64), split_ptsTo128 (outPtr + 0x20#64),
      split_ptsTo128 (outPtr + 0x30#64), split_ptsTo128 (outPtr + 0x40#64),
      split_ptsTo128 (outPtr + 0x50#64)]
    have ho18 : outPtr + 0x10#64 + 8#64 = outPtr + 0x18#64 := by bv_omega
    have ho28 : outPtr + 0x20#64 + 8#64 = outPtr + 0x28#64 := by bv_omega
    have ho38 : outPtr + 0x30#64 + 8#64 = outPtr + 0x30#64 + 8#64 := rfl
    have ho40 : outPtr + 0x40#64 = outPtr + 0x30#64 + 16#64 := by bv_omega
    have ho48 : outPtr + 0x40#64 + 8#64 = outPtr + 0x48#64 := by bv_omega
    have ho50 : outPtr + 0x50#64 = outPtr + 0x48#64 + 8#64 := by bv_omega
    have ho58 : outPtr + 0x50#64 + 8#64 = outPtr + 0x48#64 + 16#64 := by bv_omega
    rw [ho18, ho28, ho48, ho58, ho40, ho50]
    have hAuthOut := pack_auth_hdrs m outPtr (Authenticator.fromPb a) capOrk bufOrk capOmk bufOmk
      (by omega) horkLe hork63 horkNe horkBnd homkLe homk63 homkNe homkBnd
    have hDkOut := pack_byteVec_hdr m (outPtr + 0x30#64) pb.dk capDk bufDk
      (add_ofNat_bound hout (off := 0x30) (sz := 24) (by omega)) hdkLe hdk63 hdkNe hdkBnd
    have hCt1Out := pack_byteVec_hdr m (outPtr + 0x48#64) pb.ct1 capCt1 bufCt1
      (add_ofNat_bound hout (off := 0x48) (sz := 24) (by omega)) hctLe hct63 hctNe hctBnd
    refine AtomSep.pure_sepConj_intro_left hout ?_
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 outPtr .full (BitVec.ofNat 64 capOrk) ∗
        ptsToU64 (outPtr + 8#64) .full bufOrk ∗
        ptsToU64 (outPtr + 0x10#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) ∗
        orkBuf ∗
        ptsToU64 (outPtr + 0x18#64) .full (BitVec.ofNat 64 capOmk) ∗
        ptsToU64 (outPtr + 0x20#64) .full bufOmk ∗
        ptsToU64 (outPtr + 0x28#64) .full (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length) ∗
        omkBuf) ∗
      (ptsToU64 (outPtr + 0x30#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (outPtr + 0x30#64 + 8#64) .full bufDk ∗
        ptsToU64 (outPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗ dkBuf) ∗
      (ptsToU64 (outPtr + 0x48#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (outPtr + 0x48#64 + 8#64) .full bufCt1 ∗
        ptsToU64 (outPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗ ct1Buf) ∗
      ptsToU64 (outPtr + 0x60#64) .full pb.epoch) ?_
    exact AtomSep.sepConj_mono hAuthOut
      (AtomSep.sepConj_mono hDkOut (AtomSep.sepConj_mono hCt1Out AtomSep.Entails.rfl))
  rw [split_ptsTo128 pbPtr, split_ptsTo128 (pbPtr + 0x18#64)]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    (ptsTo outPtr .full (leBytes128 qA0) ∗
      ptsTo (outPtr + 0x10#64) .full (leBytes128 qA1) ∗
      ptsTo (outPtr + 0x20#64) .full (leBytes128 qA2) ∗
      ptsTo (outPtr + 0x30#64) .full (leBytes128 qDk) ∗
      ptsTo (outPtr + 0x40#64) .full (leBytes128 qM1) ∗
      ptsTo (outPtr + 0x50#64) .full (leBytes128 qM2) ∗
      ptsToU64 (outPtr + 0x60#64) .full pb.epoch ∗
      orkBuf ∗ omkBuf ∗ dkBuf ∗ ct1Buf) ∗
    (allocaRes ekL1Tail.allocas ab ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
      ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if capRk = 0 then emp else ptsToUninit bufRk capRk ∗ m.Block bufRk capRk) ∗
      ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
      ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
      (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
      m.Heap pa1 sa1)) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hOutPack AtomSep.Entails.rfl) ?_
  -- 7. Finish B3 → B4? → B5 → B6/B20 using wp_b4_drop_rk and wp_b5_drop_mk
  have hCont5 :
      (EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
          (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
        allocaRes ekL1Tail.allocas ab ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (pbPtr + 8#64) .full bufDk ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
        ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
        ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
        m.Heap pa1 sa1) ⊢
      ekWpBlk deps tp ab (fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜paLo ≤ physAfter ∧ saLo ≤ slotsAfter⌝ ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToUninit pbPtr 0x68 ∗ m.Heap physAfter slotsAfter)
        5 [.int .w64 pbPtr] := by
    refine AtomSep.Entails.trans (by sep_perm)
      (wp_b5_drop_mk deps pbPtr bufMk capMk pa1 sa1 hmk63 hmkNe
        (Frm := EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
          ptsToU64 (pbPtr + 8#64) .full bufDk ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
          ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
          ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
          ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
          ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length)) ?_)
    have h28 : pbPtr + 0x18#64 + 16#64 = pbPtr + 0x28#64 := by bv_omega
    have hfp := forget_all_pb_hdrs pbPtr (BitVec.ofNat 64 capDk) bufDk (BitVec.ofNat 64 pb.dk.length)
      (BitVec.ofNat 64 capCt1) bufCt1 (BitVec.ofNat 64 pb.ct1.length)
      (BitVec.ofNat 64 capRk) bufRk (BitVec.ofNat 64 a.rootKey.length)
      (BitVec.ofNat 64 capMk) bufMk (BitVec.ofNat 64 a.macKey.length) pb.epoch
      hdk24 hct24 hrk24 hmk24
    rw [h28] at hfp
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (pbPtr + 8#64) .full bufDk ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
        ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (pbPtr + 0x30#64 + 8#64) .full bufRk ∗
        ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
        ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch) ∗
      (EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
          (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗ m.Heap pa1 sa1)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono hfp AtomSep.Entails.rfl) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact finish_budget_post (Nat.le_trans hpaLo hpa1) (Nat.le_trans hsaLo hsa1) (by sep_perm)
  by_cases hrk0 : capRk = 0
  · subst hrk0
    simp only [↓reduceIte, beq_self_eq_true]
    exact AtomSep.Entails.trans (by sep_perm) hCont5
  · have hbvRk : (BitVec.ofNat 64 capRk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; exact hrk0 ((ofNat64_eq_zero_iff_of_lt hrk63).mp heq)
    simp only [hrk0, hbvRk, Bool.false_eq_true, ↓reduceIte]
    refine AtomSep.Entails.trans (by sep_perm)
      (wp_b4_drop_rk deps pbPtr bufRk capRk pa1 sa1 hrkNe
        (Frm := EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
            (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
          allocaRes ekL1Tail.allocas ab ∗
          ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
          ptsToU64 (pbPtr + 8#64) .full bufDk ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
          ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
          ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capRk) ∗
          ptsToU64 (pbPtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
          ptsToU64 (pbPtr + 0x48#64 + 8#64) .full bufMk ∗
          ptsToU64 (pbPtr + 0x48#64 + 16#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
          (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk))
        (AtomSep.Entails.trans (by sep_perm) hCont5))

public section

theorem ek_sent_ct1_received_from_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hmax : OptAuthMaxOk pb.auth ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_ge : ekSentCt1RecvFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_ge : ekSentCt1RecvFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstack_ge : ekSentCt1RecvFromPbStackNeed deps ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id) ctx
      (ekSentCt1RecvFromPbSpec F m.Heap m.Block outPtr pbPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [ekSentCt1RecvFromPbSpec] at hcap ⊢
  let finalPost : List Val → SepProp := fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
        (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0x68 ∗
      m.Heap physAfter slotsAfter
  have hAllocEq : ekL2Tail.allocas = ekL1Tail.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased ekL1Tail {}).2.2
  -- Extract pure register & bounds hypotheses before branching on ok vs error
  refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      ptsToUninit outPtr 0x68 ∗
      UnchunkedEkSentCt1ReceivedPBOwn m.Block pbPtr .full pb ∗
      m.Heap physAvail slotsAvail)) ?_
  refine AtomSep.Reaches.pure_left fun ⟨hx0, hx1, hout, hpb, hpaAvail, hsaAvail⟩ => ?_
  by_cases hOk : pb.dk.length = 0x960 ∧ pb.ct1.length = 0x3c0 ∧ pb.auth.isSome
  · -- Success path: B0 → B1 → B2 → B3
    rcases hOk with ⟨hdkLen, hctLen, hAuthSome⟩
    obtain ⟨a, haEq⟩ := Option.isSome_iff_exists.mp hAuthSome
    refine reaches_of_tpidrWithEnv_dupTpidr (post := finalPost)
      (ek_lower_l2 deps hpl hcode) hsp (Nat.le_trans hstack_ge hcap)
      (by
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono AtomSep.Entails.rfl
            (AtomSep.sepConj_mono AtomSep.Entails.rfl (heap_dup_tpidr m physAvail slotsAvail))) ?_
        rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
        refine AtomSep.sepExists_elim fun tp =>
          AtomSep.Entails.trans (by sep_perm) (AtomSep.sepExists_intro _ tp))
      (fun _ => AtomSep.Entails.rfl) ?_
    intro tp ab _hab
    have hArgsEq : readCallConvArgs spqrStatesUnchunked_cc rb =
        [.int .w64 outPtr, .int .w64 pbPtr] := by
      dsimp only [readCallConvArgs, spqrStatesUnchunked_cc, List.map, Arm64Loc.readMachineRegs,
        AtomSep.MachineRegs.readGpr]
      simp only [BitVec.toNat_ofNat]
      rw [hx0, hx1]
    rw [hArgsEq, hAllocEq]
    dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ⌜pbPtr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
      OptProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) .full pb.auth ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      ptsToUninit outPtr 0x68 ∗ m.Heap physAvail slotsAvail ∗
      allocaRes ekL1Tail.allocas ab) ?_
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    refine elim_spqrByteVecOwn m pbPtr pb.dk fun capDk bufDk hdk24 hdkLe hdk63 hdkNe hdkBnd => ?_
    prog_enter
    prog_steps_block
    have hdkEq : (BitVec.ofNat 64 pb.dk.length != 0x960#64) = false := by
      rw [hdkLen]; decide +kernel
    simp only [hdkEq, Bool.false_eq_true, ↓reduceIte]
    refine AtomSep.Entails.trans (by sep_perm)
      (elim_spqrByteVecOwn m (pbPtr + 0x18#64) pb.ct1 fun capCt1 bufCt1 hct24 hctLe hct63 hctNe hctBnd => ?_)
    have h28 : pbPtr + 0x18#64 + 16#64 = pbPtr + 0x28#64 := by bv_omega
    rw [h28]
    prog_enter
    prog_steps_block
    have hctEq : (BitVec.ofNat 64 pb.ct1.length != 0x3c0#64) = false := by
      rw [hctLen]; decide +kernel
    simp only [hctEq, Bool.false_eq_true, ↓reduceIte]
    rw [haEq]
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    have h24rk : pbPtr + 0x30#64 + 0x18#64 = pbPtr + 0x48#64 := by bv_omega
    rw [h24rk]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x30#64) .full a.rootKey ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x48#64) .full a.macKey ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
      ptsToU64 (pbPtr + 8#64) .full bufDk ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
      (if capDk = 0 then emp else
        ptsTo bufDk .full pb.dk ∗
        ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
        m.Block bufDk capDk) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
      ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
      (if capCt1 = 0 then emp else
        ptsTo bufCt1 .full pb.ct1 ∗
        ptsToUninit (bufCt1 + BitVec.ofNat 64 pb.ct1.length) (capCt1 - pb.ct1.length) ∗
        m.Block bufCt1 capCt1) ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      ptsToUninit outPtr 0x68 ∗ m.Heap physAvail slotsAvail ∗
      allocaRes ekL1Tail.allocas ab) ?_
    refine AtomSep.pure_sepConj_elim_left fun ha48 => ?_
    refine elim_spqrByteVecOwn m (pbPtr + 0x30#64) a.rootKey
      fun capRk bufRk hrk24 hrkLe hrk63 hrkNe hrkBnd => ?_
    prog_enter
    prog_steps_block
    have hneNiche : (BitVec.ofNat 64 capRk + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    simp only [hneNiche, Bool.false_eq_true, ↓reduceIte]
    refine AtomSep.Entails.trans (by sep_perm)
      (elim_spqrByteVecOwn m (pbPtr + 0x48#64) a.macKey
        fun capMk bufMk hmk24 hmkLe hmk63 hmkNe hmkBnd => ?_)
    have hOkRes : EkSentCt1Received.from_pb (spqrAuthApi F) pb =
        .ok { epoch := pb.epoch, auth := Authenticator.fromPb a, dk := pb.dk, ct1 := pb.ct1 } := by
      dsimp only [EkSentCt1Received.from_pb, CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE,
        CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, spqrAuthApi]
      simp only [hdkLen, hctLen, haEq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hAuthPhysEq : ekSentCt1RecvFromPbPhysNeed deps pb = deps.authPhysNeed a := by
      dsimp only [ekSentCt1RecvFromPbPhysNeed]; rw [haEq]
    have hAuthSlotsEq : ekSentCt1RecvFromPbSlotsNeed deps pb = deps.authSlotsNeed a := by
      dsimp only [ekSentCt1RecvFromPbSlotsNeed]; rw [haEq]
    have hpaAuth : deps.authPhysNeed a ≤ physAvail := by omega
    have hsaAuth : deps.authSlotsNeed a ≤ slotsAvail := by omega
    have hpaLo : physAvail - physNeed ≤ physAvail - deps.authPhysNeed a := by omega
    have hsaLo : slotsAvail - slotsNeed ≤ slotsAvail - deps.authSlotsNeed a := by omega
    have hcost := Nat.le_trans (deps.auth_phys_ge a) hpaAuth
    have ⟨hrMax, hmMax⟩ := auth_keys_le_max_of_phys hcost (by rw [← haEq]; exact hmax)
    refine AtomSep.Entails.trans (by sep_perm)
      (wp_b3_ok deps hOkRes hout hpaAuth hsaAuth hpaLo hsaLo hrMax hmMax
        hdk24 hdkLe hdk63 hdkNe hdkBnd hct24 hctLe hct63 hctNe hctBnd
        ha48 hrk24 hrkLe hrk63 hrkNe hrkBnd hmk24 hmkLe hmk63 hmkNe hmkBnd)
  · -- Error path: materialize outPtr+9 (23B) and outPtr+0x20 (72B) at Reaches level
    have hErr : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      dsimp only [EkSentCt1Received.from_pb, CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE,
        CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE]
      by_cases h1 : pb.dk.length = 0x960 ∧ pb.ct1.length = 0x3c0
      · have hnone : pb.auth = none := by
          cases h : pb.auth with
          | none => rfl
          | some _ => exact False.elim (hOk ⟨h1.1, h1.2, by rw [h]; rfl⟩)
        simp only [h1.1, h1.2, hnone, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · have hcond : (pb.dk.length == 2400 && pb.ct1.length == 960) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases hd : pb.dk.length = 0x960
          · right; intro hc; exact h1 ⟨hd, hc⟩
          · left; exact hd
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [split_out_err outPtr 0x68 72 (by omega) rfl]
    refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
      ptsToUninit (outPtr + 9#64) 23 ∗
      (ptsToUninit (outPtr + 0x20#64) 72 ∗
        ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        UnchunkedEkSentCt1ReceivedPBOwn m.Block pbPtr .full pb ∗
        m.Heap physAvail slotsAvail)) ?_
    refine AtomSep.Reaches.materialize_uninit (outPtr + 9#64) 23 fun bs23 h23 => ?_
    refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
      ptsToUninit (outPtr + 0x20#64) 72 ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗
        UnchunkedEkSentCt1ReceivedPBOwn m.Block pbPtr .full pb ∗
        m.Heap physAvail slotsAvail)) ?_
    refine AtomSep.Reaches.materialize_uninit (outPtr + 0x20#64) 72 fun tail htail => ?_
    refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        UnchunkedEkSentCt1ReceivedPBOwn m.Block pbPtr .full pb ∗
        m.Heap physAvail slotsAvail)) ?_
    refine reaches_of_tpidrWithEnv_dupTpidr (post := finalPost)
      (ek_lower_l2 deps hpl hcode) hsp (Nat.le_trans hstack_ge hcap)
      (by
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono AtomSep.Entails.rfl
            (AtomSep.sepConj_mono AtomSep.Entails.rfl
              (AtomSep.sepConj_mono AtomSep.Entails.rfl
                (AtomSep.sepConj_mono AtomSep.Entails.rfl
                  (AtomSep.sepConj_mono AtomSep.Entails.rfl (heap_dup_tpidr m physAvail slotsAvail)))))) ?_
        rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
          AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
          AtomSep.sepExists_sepConj_right]
        refine AtomSep.sepExists_elim fun tp =>
          AtomSep.Entails.trans (by sep_perm) (AtomSep.sepExists_intro _ tp))
      (fun _ => AtomSep.Entails.rfl) ?_
    intro tp ab _hab
    have hArgsEq : readCallConvArgs spqrStatesUnchunked_cc rb =
        [.int .w64 outPtr, .int .w64 pbPtr] := by
      dsimp only [readCallConvArgs, spqrStatesUnchunked_cc, List.map, Arm64Loc.readMachineRegs,
        AtomSep.MachineRegs.readGpr]
      simp only [BitVec.toNat_ofNat]
      rw [hx0, hx1]
    rw [hArgsEq, hAllocEq]
    dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ⌜pbPtr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn m.Block pbPtr .full pb.dk ∗
      SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
      OptProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) .full pb.auth ∗
      ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
      ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
      m.Heap physAvail slotsAvail ∗ allocaRes ekL1Tail.allocas ab) ?_
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    -- Read dk.len in B0
    refine elim_spqrByteVecOwn m pbPtr pb.dk fun capDk bufDk hdk24 hdkLe hdk63 hdkNe hdkBnd => ?_
    have hpaLo : physAvail - physNeed ≤ physAvail := Nat.sub_le _ _
    have hsaLo : slotsAvail - slotsNeed ≤ slotsAvail := Nat.sub_le _ _
    have hReDk := pack_byteVec_hdr m pbPtr pb.dk capDk bufDk hdk24 hdkLe hdk63 hdkNe hdkBnd
    prog_enter
    prog_steps_block
    by_cases hdkLen : pb.dk.length = 0x960
    · have hdkEq : (BitVec.ofNat 64 pb.dk.length != 0x960#64) = false := by
        rw [hdkLen]; decide +kernel
      simp only [hdkEq, Bool.false_eq_true, ↓reduceIte]
      -- B1: read ct1.len
      refine AtomSep.Entails.trans (by sep_perm)
        (elim_spqrByteVecOwn m (pbPtr + 0x18#64) pb.ct1 fun capCt1 bufCt1 hct24 hctLe hct63 hctNe hctBnd => ?_)
      have h28 : pbPtr + 0x18#64 + 16#64 = pbPtr + 0x28#64 := by bv_omega
      have hReCt1 := pack_byteVec_hdr m (pbPtr + 0x18#64) pb.ct1 capCt1 bufCt1 hct24 hctLe hct63 hctNe hctBnd
      rw [h28] at hReCt1 ⊢
      prog_enter
      prog_steps_block
      by_cases hctLen : pb.ct1.length = 0x3c0
      · have hctEq : (BitVec.ofNat 64 pb.ct1.length != 0x3c0#64) = false := by
          rw [hctLen]; decide +kernel
        simp only [hctEq, Bool.false_eq_true, ↓reduceIte]
        -- Since ¬ hOk and dk.len = 0x960 and ct1.len = 0x3c0, pb.auth = none!
        have hAuthNone : pb.auth = none := by
          cases h : pb.auth with
          | none => rfl
          | some _ => exact False.elim (hOk ⟨hdkLen, hctLen, by rw [h]; rfl⟩)
        rw [hAuthNone]
        dsimp only [OptProtoAuthenticatorOwn]
        refine AtomSep.Entails.trans (by sep_perm : _ ⊢
          (∃ₛ tailA : List (BitVec 8),
            ⌜(pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tailA.length = 40⌝ ∗
            ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
            ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA) ∗
          (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
            ptsToU64 (pbPtr + 8#64) .full bufDk ∗
            ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
            (if capDk = 0 then emp else
              ptsTo bufDk .full pb.dk ∗
              ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
              m.Block bufDk capDk) ∗
            ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
            ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
            ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
            (if capCt1 = 0 then emp else
              ptsTo bufCt1 .full pb.ct1 ∗
              ptsToUninit (bufCt1 + BitVec.ofNat 64 pb.ct1.length) (capCt1 - pb.ct1.length) ∗
              m.Block bufCt1 capCt1) ∗
            ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗
            ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
            ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
            m.Heap physAvail slotsAvail ∗ allocaRes ekL1Tail.allocas ab)) ?_
        rw [AtomSep.sepExists_sepConj_left]
        refine AtomSep.sepExists_elim fun tailA => ?_
        rw [AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨ha48, htailA⟩ => ?_
        prog_enter
        prog_steps_block
        have hcmn : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
        simp only [hcmn, ↓reduceIte]
        refine AtomSep.Entails.trans ?_
          (wp_b17_auth_none deps hErr hout hpaLo hsaLo h23 htail ha48 htailA)
        refine AtomSep.Entails.trans (by sep_perm : _ ⊢
          allocaRes ekL1Tail.allocas ab ∗
          (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
            ptsToU64 (pbPtr + 8#64) .full bufDk ∗
            ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
            (if capDk = 0 then emp else
              ptsTo bufDk .full pb.dk ∗
              ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
              m.Block bufDk capDk)) ∗
          (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
            ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
            ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
            (if capCt1 = 0 then emp else
              ptsTo bufCt1 .full pb.ct1 ∗
              ptsToUninit (bufCt1 + BitVec.ofNat 64 pb.ct1.length) (capCt1 - pb.ct1.length) ∗
              m.Block bufCt1 capCt1)) ∗
          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          ptsToU64 (pbPtr + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (pbPtr + 0x30#64 + 8#64) .full tailA ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap physAvail slotsAvail) ?_
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.bupd_intro _)
            (AtomSep.sepConj_mono hReDk (AtomSep.sepConj_mono hReCt1 AtomSep.Entails.rfl)))
          (by sep_perm)
      · -- ct1.len ≠ 0x3c0 → B7
        have hctNeBv : (BitVec.ofNat 64 pb.ct1.length != 0x3c0#64) = true := by
          rw [bne_iff_ne]; intro heq
          have hto := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pb.ct1.length < 2 ^ 64 by omega)] at hto
          exact hctLen hto
        simp only [hctNeBv, ↓reduceIte]
        refine AtomSep.Entails.trans ?_ (wp_b7_err deps hErr hout hpb hpaLo hsaLo h23 htail)
        refine AtomSep.Entails.trans (by sep_perm : _ ⊢
          allocaRes ekL1Tail.allocas ab ∗
          (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
            ptsToU64 (pbPtr + 8#64) .full bufDk ∗
            ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
            (if capDk = 0 then emp else
              ptsTo bufDk .full pb.dk ∗
              ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
              m.Block bufDk capDk)) ∗
          (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
            ptsToU64 (pbPtr + 0x18#64 + 8#64) .full bufCt1 ∗
            ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
            (if capCt1 = 0 then emp else
              ptsTo bufCt1 .full pb.ct1 ∗
              ptsToUninit (bufCt1 + BitVec.ofNat 64 pb.ct1.length) (capCt1 - pb.ct1.length) ∗
              m.Block bufCt1 capCt1)) ∗
          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
          ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
          OptProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) .full pb.auth ∗
          ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap physAvail slotsAvail) ?_
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.bupd_intro _)
            (AtomSep.sepConj_mono hReDk (AtomSep.sepConj_mono hReCt1 AtomSep.Entails.rfl)))
          (by sep_perm)
    · -- dk.len ≠ 0x960 → B7
      have hdkNeBv : (BitVec.ofNat 64 pb.dk.length != 0x960#64) = true := by
        rw [bne_iff_ne]; intro heq
        have hto := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pb.dk.length < 2 ^ 64 by omega)] at hto
        exact hdkLen hto
      simp only [hdkNeBv, ↓reduceIte]
      refine AtomSep.Entails.trans ?_ (wp_b7_err deps hErr hout hpb hpaLo hsaLo h23 htail)
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        allocaRes ekL1Tail.allocas ab ∗
        (ptsToU64 pbPtr .full (BitVec.ofNat 64 capDk) ∗
          ptsToU64 (pbPtr + 8#64) .full bufDk ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.dk.length) ∗
          (if capDk = 0 then emp else
            ptsTo bufDk .full pb.dk ∗
            ptsToUninit (bufDk + BitVec.ofNat 64 pb.dk.length) (capDk - pb.dk.length) ∗
            m.Block bufDk capDk)) ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail ∗
        SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.ct1 ∗
        OptProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) .full pb.auth ∗
        ptsToU64 (pbPtr + 0x60#64) .full pb.epoch ∗ m.Heap physAvail slotsAvail) ?_
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono (AtomSep.bupd_intro _)
          (AtomSep.sepConj_mono hReDk AtomSep.Entails.rfl))
        (by sep_perm)

end

end LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked
