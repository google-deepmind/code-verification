/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import GeneratedLean.VDec.CliV5SpqrDropOptPbCt1SentDecomp
import GeneratedLean.VDec.CliV5SpqrDropPbChainDecomp
import GeneratedLean.VDec.CliV5SpqrDropOptPbPolyEncDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_ratchet` Protobuf SPQR Drop Glues (`Cli.SpqrSendDropPb`)

Verifies `drop_opt_pb_ct1_sent_fixed_ok`, `drop_pb_chain_fixed_ok`, and
`drop_opt_pb_poly_encoder_fixed_ok` for [LibsignalBinary](../../../README.md)
using ProofLib V5 (`ProofLib.Arm64.V5` Tier 0 `MidProg`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPb

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_uninit_of_full)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.IPM (ptsToU64_to_uninit ptsToU32_to_uninit)
open ProofLib.V4 (Val CallConv CallConvId CallConvTable V4Fn V4CallSpec AllocaId SymId)
open ProofLib.Arm64.V4 (Arm64Loc arm64V4Arch Arm64EnvCtx Arm64AtomCalleeDesc
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout aapcs64CallConv callConvToCallSig?)
open ProofLib.Arm64.V4.V4CallSpec (toCallSpec)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgCall wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals arm64ProgLinked_empty
  arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochPB ChainPB PolynomialEncoder V1State pbToProtoPolyEncoder)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (dropOptPbCt1SentAtom dropPbChainAtom
  dropOptPbPolyEncoderAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (OptProtoAuthenticatorOwn PolynomialEncoderPBOwn
  OptPolyEncoderPBOwn UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (DeallocOk freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec atomVeneers_of_placement DropSlotReady DropSliceReady byteVecOwn_to_dropSlotReady
  byteVecSliceOwn_to_dropSliceReady dropSlotReady_open dropSliceReady_cons vecHdr24_to_uninit
  vecHdr24_to_uninit_off pair_u32_pad4_to_uninit8 niche_to_uninit cap_ofNat64_eq_zero_iff
  cap_add1_ne_zero ofNat64_sub_one)
open GeneratedLean.VDec.CliV5SpqrDropOptPbCt1SentDecomp (cliSpqrDropOptPbCt1Sent_hints
  cliSpqrDropOptPbCt1Sent_l2 cliSpqrDropOptPbCt1Sent_lowerSoundWith)
open GeneratedLean.VDec.CliV5SpqrDropPbChainDecomp (cliSpqrDropPbChain_hints
  cliSpqrDropPbChain_l2 cliSpqrDropPbChain_lowerSoundWith)
open GeneratedLean.VDec.CliV5SpqrDropOptPbPolyEncDecomp (cliSpqrDropOptPbPolyEnc_hints
  cliSpqrDropOptPbPolyEnc_l2 cliSpqrDropOptPbPolyEnc_lowerSoundWith)

/-! ## 1. Shared V5 Harness & Reclamation Helpers -/

private def dropCcTable : CallConvTable Arm64Loc :=
  { lookup := fun | 0 => some (aapcs64CallConv 1 0 0 0 false)
                  | 1 => some (aapcs64CallConv 3 0 0 0 false) | _ => none }

private def UninitBupd (p : BitVec 64) (n : Nat) : SepProp := |==> ptsToUninit p n

private def deallocPre (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (bupd : Bool) (req pa sa : Nat) : List (BitVec 64) → SepProp
  | [p, _, _] => ⌜p ≠ 0#64⌝ ∗ (match bupd with | false => ptsToUninit p req | true => UninitBupd p req) ∗
      block p req ∗ heap pa sa
  | _ => ⌜False⌝

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bupd : Bool) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0 (deallocPre m.Block m.Heap bupd req pa sa) (fun _ _ => m.Heap pa sa)

private theorem dealloc_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (bupd : Bool) (req pa sa deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      { stackNeed := deallocSN,
        pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗
          (match bupd with | false => ptsToUninit rb.x0 req | true => UninitBupd rb.x0 req) ∗
          m.Block rb.x0 req ∗ m.Heap pa sa,
        post := fun _ _ => m.Heap pa sa } := by
  intro rb0 stackAvail hsp hle
  have h1 := dealloc_no_refund_ok m rb0.x0 req pa sa deallocSN hdealloc rb0 stackAvail hsp hle
  dsimp only [freeBlockNoRefundSpec] at h1 ⊢
  refine AtomSep.Reaches.bupd_left ?_ h1
  ipm enter as [hctx, [hreg, [hstk, [pure hne, [hu, [hblk, hheap]]]]]]
  cases bupd <;>
    (try (dsimp only [UninitBupd]; ipm update hu from hyp hu);
     ipm update intro
     ipm goal split left [hctx]; · ipm goal exact hctx
     ipm goal split left [hreg]; · ipm goal exact hreg
     ipm goal split left [hstk]; · ipm goal exact hstk
     ipm goal split; · exact ⟨rfl, hne⟩
     ipm frame!)

private def dropExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (entry : BitVec 64) : Arm64EnvCtx :=
  { symAddr := fun | 0 => pl.symAddr rustDeallocSym | _ => entry,
    calls := fun s c sp => s = 0 ∧ c = 1 ∧ ∃ bupd req, sp = deallocV4Spec m bupd req pa sa,
    callsInd := fun _ _ _ => False, callConvs := dropCcTable }

private theorem dropExt_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (entry : BitVec 64) (bupd : Bool) (req : Nat) :
    (dropExt m pa sa entry).calls 0 1 (deallocV4Spec m bupd req pa sa) := ⟨rfl, rfl, bupd, req, rfl⟩

private theorem dropExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa deallocSN stackNeed : Nat) (entry : BitVec 64) (hdealloc : DeallocOk pl ctx m deallocSN) :
    Arm64ExtSound onExit ctx (dropExt m pa sa entry) (fun | 0 => deallocSN | _ => stackNeed) .sysv := by
  intro s cId c sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, bupd, req, rfl⟩
  dsimp only [dropExt, dropCcTable] at hCc; injection hCc with hCc; subst hCc
  dsimp only at hSig
  have hSigEq : sig = CallSig.c 3 0 deallocSN .sysv := Option.some.inj hSig.symm
  subst hSigEq
  exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 0) (stackNeed := deallocSN)
    (le_refl _) (fun _ => by dsimp only [aapcs64GprVals, deallocPre]; exact Entails.refl _)
    (fun _ _ => Entails.refl _) (dealloc_poly_ok m bupd req pa sa deallocSN hdealloc)

private def dropProg (fn : V4Fn) (abPred : (AllocaId → BitVec 64) → Prop) : MidProg :=
  MidProg.add MidProg.empty 1 { fn := fn, cc := 0, abPred := abPred }

private def dropPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz pa sa : Nat) : List Val → SepProp :=
  fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit ptr sz ∗ m.Heap pa sa)

private def dropCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (entry : BitVec 64) (fn : V4Fn)
    (abPred : (AllocaId → BitVec 64) → Prop) (ab : AllocaId → BitVec 64) (ptr : BitVec 64) (sz : Nat) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := dropProg fn abPred, ext := dropExt m pa sa entry, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := fn, ab := ab,
    post := dropPost m ptr sz pa sa, tailPost := dropPost m ptr sz pa sa }

private theorem drop_lower_hCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {ext envCtx : Arm64EnvCtx} {deallocSN stackNeed : Nat}
    {callees : List Arm64AtomCalleeDesc} {ccTable : CallConvTable Arm64Loc}
    (hCallees : callees = [{
      sym := 0, target := .sym rustDeallocSym false,
      addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false))
    (hExtSym0 : ext.symAddr 0 = pl.symAddr rustDeallocSym) (hExtCc : ext.callConvs = dropCcTable)
    (hEnv : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
      ext.callConvs.lookup cId = some c →
      callConvToCallSig? c ((fun | 0 => deallocSN | _ => stackNeed) s) .sysv = some sig →
      envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (toCallSpec sig sp)) :
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ callees → ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc deallocSN desc.flavor = some sig → envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (toCallSpec sig spec) := by
  intro desc calleeCc sig spec hMem hLu hSig hCall
  rw [hCallees, List.mem_singleton] at hMem; subst hMem
  dsimp only at hLu hSig hCall ⊢; rw [hCc1] at hLu; injection hLu with hLu; subst hLu
  refine ⟨rfl, ?_⟩
  rw [show pl.resolveTarget (.sym rustDeallocSym false) 0 = ext.symAddr 0 by
    simp [LinkPlacement.resolveTarget, hExtSym0]]
  exact hEnv 0 1 (aapcs64CallConv 3 0 0 0 false) sig spec (by simp [hExtCc, dropCcTable]) hSig hCall

private theorem dropGlue_of_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (sz pa sa frameSize deallocSN : Nat) (ownPred : SepProp)
    (atom : CodeAtom) (fn : V4Fn) (abPred : (AllocaId → BitVec 64) → Prop)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (dropExt m pa sa (pl.atomAddr atom.id)).symAddr →
      envCtx.callsInd = (dropExt m pa sa (pl.atomAddr atom.id)).callsInd →
      envCtx.callConvs = (dropExt m pa sa (pl.atomAddr atom.id)).callConvs →
      (∀ s cId c sig sp, (dropExt m pa sa (pl.atomAddr atom.id)).callConvs.lookup cId = some c →
        callConvToCallSig? c ((fun | 0 => deallocSN | _ => frameSize + deallocSN) s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit ((dropExt m pa sa (pl.atomAddr atom.id)).symAddr s) (toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (frameSize + deallocSN) .sysv abPred fn)
    (hBody : (ownPred ∗ m.Heap pa sa) ⊢
      wpProgCall arm64V4Arch .erased (dropProg fn abPred) (dropExt m pa sa (pl.atomAddr atom.id))
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [.int .w64 ptr] (dropPost m ptr sz pa sa)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (dropGlueFixedSpec m.Heap ptr sz ownPred pa sa (frameSize + deallocSN)) := by
  have hLinked : Arm64ProgLinked onExit ctx (dropProg fn abPred)
      (dropExt m pa sa (pl.atomAddr atom.id)) (fun | 0 => deallocSN | _ => frameSize + deallocSN) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty
      (dropExtSound m pa sa deallocSN (frameSize + deallocSN) (pl.atomAddr atom.id) hdealloc))
      (sym := 1) (mf := { fn := fn, cc := 0, abPred := abPred })
      (cc := aapcs64CallConv 1 0 0 0 false) rfl hLower
  refine AtomSep.AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (le_refl _)
    (fun | [p] => ⌜p = ptr⌝ ∗ ownPred ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit ptr sz ∗ m.Heap pa sa))
    (fun _ => by dsimp only [dropGlueFixedSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp only [dropGlueFixedSpec]; exact Entails.refl _) ?_
  intro xs hlen; rcases xs with _ | ⟨p, _ | _⟩ <;> simp at hlen
  dsimp only [List.map]; ipm enter as [drop, [pure hp, [hown, hheap]]]; subst hp
  ipm goal apply by hBody; ipm frame!

private theorem drop_prog_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {pa sa sz : Nat} {entry ptr : BitVec 64}
    {fn : V4Fn} {abPred : (AllocaId → BitVec 64) → Prop} {Pre : SepProp}
    (hAllocas : fn.allocas = [])
    (hBody : ∀ ab, abPred ab → Pre ⊢ (dropCtx m pa sa entry fn abPred ab ptr sz).wpFn [.int .w64 ptr]) :
    Pre ⊢ wpProgCall arm64V4Arch .erased (dropProg fn abPred) (dropExt m pa sa entry)
      { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [.int .w64 ptr] (dropPost m ptr sz pa sa) :=
  wpProgCall_enter_noAllocas (A := arm64V4Arch) (lm := .erased)
    (P := dropProg fn abPred) (ext := dropExt m pa sa entry) (cfg := { tlsBase := 0#64 })
    (onExit := fun o _ => onExit o) (sym := 1) (cc := 0) (mf := { fn := fn, cc := 0, abPred := abPred })
    (by dsimp only [dropProg]; exact MidProg.lookup_add_eq MidProg.empty 1 _) rfl hAllocas hBody

private theorem cap_add1_eq_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
  beq_eq_false_iff_ne.mpr (cap_add1_ne_zero hcap)

private theorem cap_ne_zero_false {cap : Nat} (hne : cap ≠ 0) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = false :=
  Bool.eq_false_iff.mpr fun h => hne ((cap_ofNat64_eq_zero_iff hcap).mp h)

private theorem ne_one_eq_false {n : Nat} (hge : 2 ≤ n) (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n == 1#64) = false :=
  beq_eq_false_iff_ne.mpr fun h => by
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at h'; omega

private theorem elemPtr_step_bnd (p : BitVec 64) (step k : Nat)
    (h : p.toNat + (k + 1) * step ≤ 2 ^ 64) : (p + BitVec.ofNat 64 step).toNat + k * step ≤ 2 ^ 64 := by
  rw [Nat.add_mul, Nat.one_mul] at h
  by_cases hlt : p.toNat + step < 2 ^ 64
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hks : k * step = 0 := by omega
    rw [hks, Nat.add_zero]; exact Nat.le_of_lt (p + BitVec.ofNat 64 step).isLt

private theorem bupd_uninit_merge (p : BitVec 64) (m n : Nat) :
    (|==> ptsToUninit p m ∗ |==> ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ |==> ptsToUninit p (m + n) := by
  ipm enter as [h1, h2]; ipm update hu1 from hyp h1; ipm update hu2 from hyp h2
  ipm have hu := combine [hu1, hu2]; ipm update intro; ipm goal exact hu

private theorem bupd_uninit_merge_off (base : BitVec 64) (off m n : Nat) :
    (|==> ptsToUninit (base + BitVec.ofNat 64 off) m ∗
      |==> ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) (m + n) := by
  have h := bupd_uninit_merge (base + BitVec.ofNat 64 off) m n
  rwa [show (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 m = base + BitVec.ofNat 64 (off + m) by bv_omega] at h

private theorem dropSlotReady_open_off (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (base : BitVec 64) (off : Nat) :
    DropSlotReady block elemSize (base + BitVec.ofNat 64 off) ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
        ⌜(base + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧
          cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 (base + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full bufPtr ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full lenWord ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) := by
  have h := dropSlotReady_open block elemSize (base + BitVec.ofNat 64 off)
  rwa [show (base + BitVec.ofNat 64 off) + 8#64 = base + BitVec.ofNat 64 (off + 8) by bv_omega,
       show (base + BitVec.ofNat 64 off) + 16#64 = base + BitVec.ofNat 64 (off + 16) by bv_omega] at h

private theorem optProtoAuth_to_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (off : Nat) {auth} :
    ProtoAuthenticatorOwn m.Block (base + BitVec.ofNat 64 off) .full auth ⊢
      |==> (DropSlotReady m.Block 1 (base + BitVec.ofNat 64 off) ∗
        DropSlotReady m.Block 1 (base + BitVec.ofNat 64 (off + 24))) := by
  ipm enter as h; ipm ctx unfold [ProtoAuthenticatorOwn]; ipm have [pure _, [hrk, hmk]] from hyp h
  rw [show (base + BitVec.ofNat 64 off) + 24#64 = base + BitVec.ofNat 64 (off + 24) by bv_omega]
  ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (base + BitVec.ofNat 64 off) auth.rootKey
  ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (base + BitVec.ofNat 64 (off + 24)) auth.macKey
  ipm update intro; ipm frame!

private theorem optChainParams_to_uninit12 (p : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    ipm enter as h; dsimp only [OptChainParamsPBOwn]
    ipm have exists tail, [pure hp, [h0, h1]] from hyp h; rcases hp with ⟨_, hl⟩
    have h1' := ptsTo_uninit_of_full (p + 4#64) tail; rw [hl] at h1'
    ipm update hu0 consuming h0 by ptsToU32_to_uninit; ipm update hu1 consuming h1 by h1'
    ipm have hu := combine [hu0, hu1]; ipm update intro; ipm goal exact hu
  | some _ =>
    ipm enter as h; dsimp only [OptChainParamsPBOwn]; ipm have [pure _, [h0, [h1, h2]]] from hyp h
    ipm update hu0 consuming h0 by ptsToU32_to_uninit; ipm update hu1 consuming h1 by ptsToU32_to_uninit
    ipm update hu2 consuming h2 by ptsToU32_to_uninit
    ipm have hu01 := combine [hu0, hu1]; ipm have hu := combine [hu01, hu2]
    ipm update intro; ipm goal exact hu

private theorem chainPb_tail32_to_uninit (p : BitVec 64) (ep0 ep1 : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) (dir : BitVec 32) :
    (ptsToU64 p .full ep0 ∗ ptsToU64 (p + 8#64) .full ep1 ∗
      OptChainParamsPBOwn (p + 16#64) .full opt ∗ ptsToU32 (p + 28#64) .full dir) ⊢
      |==> ptsToUninit p 32 := by
  ipm enter as [h0, [h1, [h2, h3]]]
  ipm update hu0 consuming h0 by ptsToU64_to_uninit; ipm update hu1 consuming h1 by ptsToU64_to_uninit
  ipm update hu2 consuming h2 by optChainParams_to_uninit12 (p + 16#64) opt
  ipm update hu3 consuming h3 by ptsToU32_to_uninit
  ipm have hu01 := combine [hu0, hu1]; ipm have hu012 := combine [hu01, hu2]
  ipm have hu := combine [hu012, hu3]; ipm update intro; ipm goal exact hu

private theorem buf_to_ready {P Q R : SepProp} (cap : Nat) (h : P ⊢ |==> Q) :
    (if cap = 0 then emp else P ∗ R) ⊢ |==> (if cap = 0 then emp else Q ∗ R) := by
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; exact AtomSep.bupd_intro _
  · simp only [hc, ↓reduceIte]; ipm enter as [hp, hr]; ipm update hq consuming hp by h; ipm update intro; ipm frame!

private abbrev ct1Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64) (ptr : BitVec 64) :=
  dropCtx m pa sa (pl.atomAddr dropOptPbCt1SentAtom.id) cliSpqrDropOptPbCt1Sent_l2
    (FrameChunksAbLayout cliSpqrDropOptPbCt1Sent_hints.frameSize cliSpqrDropOptPbCt1Sent_hints.chunks) ab ptr 0x80

private abbrev chainCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64) (ptr : BitVec 64) :=
  dropCtx m pa sa (pl.atomAddr dropPbChainAtom.id) cliSpqrDropPbChain_l2
    (FrameChunksAbLayout cliSpqrDropPbChain_hints.frameSize cliSpqrDropPbChain_hints.chunks) ab ptr 0x50

private abbrev peCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64) (ptr : BitVec 64) :=
  dropCtx m pa sa (pl.atomAddr dropOptPbPolyEncoderAtom.id) cliSpqrDropOptPbPolyEnc_l2
    (FrameChunksAbLayout cliSpqrDropOptPbPolyEnc_hints.frameSize cliSpqrDropOptPbPolyEnc_hints.chunks) ab ptr 0x38

set_option hygiene false in
local macro "v5_drop_glue_start " atom:term "," l2:term "," lowerSound:term ","
    sz:term "," fs:term "," ownPred:term : tactic =>
  `(tactic| (
    have _hCode : ctx ⊢ CodeAtomLoaded $atom pl := by
      refine Entails.trans hctx ?_; dsimp only [CliSpqrSendLoadedCtx]; sep_cancel
    refine dropGlue_of_v5 m ptr $sz physAvail slotsAvail $fs deallocSN $ownPred $atom $l2 _ hdealloc
      (fun envCtx _ _ _ hEnv =>
        $lowerSound onExit pl ctx envCtx deallocSN (fun _ => deallocSN)
          _hCode (atomVeneers_of_placement $atom hpl) (fun _ _ => le_refl _)
          (drop_lower_hCalls rfl rfl rfl rfl hEnv)) ?_))

set_option hygiene false in
local macro "v5_drop_niche_none " sz:term "," tailLen:term : tactic =>
  `(tactic| (
    ipm enter as [_hown, _hheap]
    try ipm ctx unfold [OptUnchunkedCt1SentPBOwn]
    try ipm ctx unfold [OptPolyEncoderPBOwn]
    ipm have exists _tail, [pure _hp, [_hn, _ht]] from hyp _hown; rcases _hp with ⟨_, _hl⟩
    (v5_ipm_do refine drop_prog_enter rfl fun _ab _ => ?_)
    (v5_ipm_do (prog_steps_block; (prog_branch_true by decide); prog_steps_block))
    dsimp only [dropCtx, dropPost, matchGprList]
    ipm update _hu consuming [_hn, _ht] by niche_to_uninit ptr $sz $tailLen (by omega) _tail _hl
    ipm update intro; ipm frame!))

set_option hygiene false in
local macro "v5_slot_branch " cap:ident "," hcap63:term "," htail:ident ","
    hDealloc:term "," req:term "," hdr:tactic "," cont:tactic : tactic =>
  `(tactic| (
    by_cases _hc : $cap = 0
    · subst _hc; simp only [↓reduceIte]; ipm ctx clear [$htail]
      (v5_ipm_do prog_steps_block); ($hdr:tactic); ($cont:tactic)
    · simp only [_hc, ↓reduceIte]; try simp only [Nat.mul_one]
      ipm have [_hbu, _hblk] from hyp $htail
      (v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_ne_zero_false _hc $hcap63))
      (v5_ipm_do prog_steps_block); try simp only [BitVec.zero_or]
      (v5_ipm_do (prog_ext_call! ($hDealloc $req) => _))
      (v5_ipm_do prog_steps 1); ($hdr:tactic); ($cont:tactic)))

set_option hygiene false in
local macro "v5_tail_slot_branch " cap:ident "," hcap63:term "," htail:ident ","
    hDealloc:term "," req:term "," hdr:tactic "," finish:tactic : tactic =>
  `(tactic| (
    by_cases _hc : $cap = 0
    · subst _hc; simp only [↓reduceIte]; ipm ctx clear [$htail]
      (v5_ipm_do (prog_steps_block; prog_steps_block)); ($hdr:tactic); ($finish:tactic)
    · simp only [_hc, ↓reduceIte]; try simp only [Nat.mul_one]
      ipm have [_hbu, _hblk] from hyp $htail
      (v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_ne_zero_false _hc $hcap63))
      (v5_ipm_do prog_steps_block); try simp only [BitVec.zero_or]
      (v5_ipm_do (prog_ext_call! ($hDealloc $req) => _)); ($hdr:tactic); ($finish:tactic)))

set_option hygiene false in
local macro "v5_drop_ready0 " hs:ident "," base:term "," hDealloc:term "," hu:ipmPat "," cont:tactic : tactic =>
  `(tactic| (
    ipm have exists _cap, exists _buf, exists _len,
      [pure _hp, [_hcap, [_hbuf, [_hlen, _htail]]]] consuming $hs by dropSlotReady_open m.Block 1 $base
    rcases _hp with ⟨_, _hcap63, _, _hne⟩
    v5_slot_branch _cap, _hcap63, _htail, $hDealloc, _cap,
      (ipm have $hu consuming [_hcap, _hbuf, _hlen] by vecHdr24_to_uninit $base _ _buf _len), ($cont:tactic)))

set_option hygiene false in
local macro "v5_drop_ready " hs:ident "," base:term "," off:term "," hDealloc:term "," hu:ipmPat "," cont:tactic : tactic =>
  `(tactic| (
    ipm have exists _cap, exists _buf, exists _len,
      [pure _hp, [_hcap, [_hbuf, [_hlen, _htail]]]] consuming $hs by dropSlotReady_open_off m.Block 1 $base $off
    rcases _hp with ⟨_, _hcap63, _, _hne⟩
    v5_slot_branch _cap, _hcap63, _htail, $hDealloc, _cap,
      (ipm have $hu consuming [_hcap, _hbuf, _hlen] by vecHdr24_to_uninit_off $base $off _ _buf _len), ($cont:tactic)))

set_option hygiene false in
local macro "v5_drop_ready_tail " hs:ident "," base:term "," off:term "," hDealloc:term "," hu:ipmPat "," finish:tactic : tactic =>
  `(tactic| (
    ipm have exists _cap, exists _buf, exists _len,
      [pure _hp, [_hcap, [_hbuf, [_hlen, _htail]]]] consuming $hs by dropSlotReady_open_off m.Block 1 $base $off
    rcases _hp with ⟨_, _hcap63, _, _hne⟩
    v5_tail_slot_branch _cap, _hcap63, _htail, $hDealloc, _cap,
      (ipm have $hu consuming [_hcap, _hbuf, _hlen] by vecHdr24_to_uninit_off $base $off _ _buf _len), ($finish:tactic)))

/-! ## 2. `drop_in_place<Option<pqrpb::v1_state::unchunked::Ct1Sent>>` (`dropOptPbCt1SentAtom`) -/

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::unchunked::Ct1Sent>>` (`0x80` B). -/
theorem drop_opt_pb_ct1_sent_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option V1State.Unchunked.Ct1Sent) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt) physAvail slotsAvail (32 + deallocSN)) := by
  v5_drop_glue_start dropOptPbCt1SentAtom, cliSpqrDropOptPbCt1Sent_l2,
    cliSpqrDropOptPbCt1Sent_lowerSoundWith, 0x80, 32, (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt)
  let hDealloc (req : Nat) := dropExt_dealloc m physAvail slotsAvail (pl.atomAddr dropOptPbCt1SentAtom.id) false req
  cases opt with
  | none => v5_drop_niche_none 0x80, 120
  | some u =>
    ipm enter as [hown, hheap]; ipm ctx unfold [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
    ipm have [pure _, [hhdr, [hes, [hct1, [hauth, hep]]]]] from hyp hown
    ipm update hs0 consuming hhdr by byteVecOwn_to_dropSlotReady m ptr u.hdr
    ipm update hs1 consuming hes by byteVecOwn_to_dropSlotReady m (ptr + 0x18#64) u.es
    ipm update hs2 consuming hct1 by byteVecOwn_to_dropSlotReady m (ptr + 0x30#64) u.ct1
    ipm have hep8 consuming hep by ptsToU64_to_uninit (ptr + 0x78#64) u.epoch
    ipm have exists cap0, exists buf0, exists len0,
      [pure hp0, [hcap0, [hbuf0, [hlen0, htail0]]]] consuming hs0 by dropSlotReady_open m.Block 1 ptr
    rcases hp0 with ⟨_, hcap0_63, _, _⟩; simp only [Nat.mul_one]
    let hdrState : SepProp :=
      ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (ptr + 8#64) .full buf0 ∗
      ptsToU64 (ptr + 16#64) .full len0 ∗
      (if cap0 = 0 then emp else ptsToUninit buf0 cap0 ∗ m.Block buf0 cap0) ∗
      DropSlotReady m.Block 1 (ptr + 0x18#64) ∗ DropSlotReady m.Block 1 (ptr + 0x30#64)
    have hBlk6_all : ∀ ab,
        (hdrState ∗ |==> ptsToUninit (ptr + 0x48#64) 56 ∗ m.Heap physAvail slotsAvail) ⊢
        (ct1Ctx m physAvail slotsAvail ab ptr).wpBlk 6 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 ptr] := by
      intro ab
      have hBlk10 : (|==> ptsToUninit ptr 48 ∗ DropSlotReady m.Block 1 (ptr + 0x30#64) ∗
          |==> ptsToUninit (ptr + 0x48#64) 56 ∗ m.Heap physAvail slotsAvail) ⊢
          (ct1Ctx m physAvail slotsAvail ab ptr).wpBlk 10 [.int .w64 ptr] := by
        ipm enter as [hu01, [hs2, [huAE, hheap]]]
        v5_drop_ready_tail hs2, ptr, 48, hDealloc, hu2, (
          dsimp only [ct1Ctx, dropCtx, dropPost, matchGprList]
          ipm have hu012 consuming [hu01, hu2] by bupd_uninit_merge ptr 48 24
          ipm have hu128 consuming [hu012, huAE] by bupd_uninit_merge ptr 72 56
          ipm update hu from hyp hu128; ipm update intro; ipm frame!)
      have hBlk8 : (|==> ptsToUninit ptr 24 ∗ DropSlotReady m.Block 1 (ptr + 0x18#64) ∗
          DropSlotReady m.Block 1 (ptr + 0x30#64) ∗ |==> ptsToUninit (ptr + 0x48#64) 56 ∗
          m.Heap physAvail slotsAvail) ⊢ (ct1Ctx m physAvail slotsAvail ab ptr).wpBlk 8 [.int .w64 ptr] := by
        ipm enter as [hu0, [hs1, [hs2, [huAE, hheap]]]]
        v5_drop_ready hs1, ptr, 24, hDealloc, hu1, (
          ipm have hu01 consuming [hu0, hu1] by bupd_uninit_merge ptr 24 24
          ipm goal apply by hBlk10; ipm frame!)
      dsimp only [hdrState]
      ipm enter as [[hcap0, [hbuf0, [hlen0, [htail0, [hs1, hs2]]]]], [huAE, hheap]]
      v5_slot_branch cap0, hcap0_63, htail0, hDealloc, cap0,
        (ipm have hu0 consuming [hcap0, hbuf0, hlen0] by vecHdr24_to_uninit ptr _ buf0 len0),
        (ipm goal apply by hBlk8; ipm frame!)
    cases u.auth with
    | none =>
      ipm ctx unfold [OptProtoAuthenticatorOwn]
      ipm have exists atail, [pure hap, [han, hat]] from hyp hauth; rcases hap with ⟨_, hal⟩
      v5_ipm_do refine drop_prog_enter rfl fun ab _ => ?_
      v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_add1_eq_false hcap0_63)
      v5_ipm_do (prog_steps_block; prog_branch_true by decide)
      ipm have huAuth consuming [han, hat] by niche_to_uninit (ptr + 0x48#64) 48 40 (by omega) atail hal
      ipm have huAE consuming [huAuth, hep8] by bupd_uninit_merge_off ptr 72 48 8
      ipm goal apply by hBlk6_all ab; dsimp only [hdrState]; ipm frame!
    | some _ =>
      ipm ctx unfold [OptProtoAuthenticatorOwn]
      ipm update [hsRk, hsMk] consuming hauth by optProtoAuth_to_ready m ptr 72
      ipm have exists capA, exists bufA, exists lenA,
        [pure hpA, [hcapA, [hbufA, [hlenA, htailA]]]] consuming hsRk by dropSlotReady_open_off m.Block 1 ptr 72
      rcases hpA with ⟨_, hcapA_63, _, _⟩
      v5_ipm_do refine drop_prog_enter rfl fun ab _ => ?_
      v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_add1_eq_false hcap0_63)
      v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_add1_eq_false hcapA_63)
      have hBlk4 : (|==> ptsToUninit (ptr + 0x48#64) 24 ∗ DropSlotReady m.Block 1 (ptr + 0x60#64) ∗
          hdrState ∗ |==> ptsToUninit (ptr + 0x78#64) 8 ∗ m.Heap physAvail slotsAvail) ⊢
          (ct1Ctx m physAvail slotsAvail ab ptr).wpBlk 4 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 ptr] := by
        ipm enter as [huRk, [hsMk, [hhdrState, [hep8, hheap]]]]
        v5_drop_ready hsMk, ptr, 96, hDealloc, huMk, (
          ipm have huAuth consuming [huRk, huMk] by bupd_uninit_merge_off ptr 72 24 24
          ipm have huAE consuming [huAuth, hep8] by bupd_uninit_merge_off ptr 72 48 8
          ipm goal apply by hBlk6_all ab; ipm frame!)
      v5_slot_branch capA, hcapA_63, htailA, hDealloc, capA,
        (ipm have huRk consuming [hcapA, hbufA, hlenA] by vecHdr24_to_uninit_off ptr 72 _ bufA lenA),
        (ipm goal apply by hBlk4; dsimp only [hdrState]; ipm frame!)

/-! ## 3. `drop_in_place<pqrpb::Chain>` (`dropPbChainAtom`) -/

private def OptDirReady (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) : SepProp :=
  (∃ₛ tail : List (BitVec 8), ⌜tail.length = 48⌝ ∗ ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ∨ₛ
  (DropSlotReady block 1 p ∗ DropSlotReady block 1 (p + 24#64) ∗ |==> ptsToUninit (p + 48#64) 8)

private theorem optDirReady_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    OptDirReady block p ⊢
      (∃ₛ tail : List (BitVec 8), ⌜tail.length = 48⌝ ∗ ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ∨ₛ
      (DropSlotReady block 1 p ∗ DropSlotReady block 1 (p + 24#64) ∗ |==> ptsToUninit (p + 48#64) 8) := Entails.refl _

private def ChainEpochReadySlice (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => OptDirReady block basePtr ∗ OptDirReady block (basePtr + 56#64) ∗ ChainEpochReadySlice block (basePtr + 112#64) n

private theorem chainEpochReadySlice_cons (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (n : Nat) :
    ChainEpochReadySlice block p (n + 1) ⊢
      OptDirReady block p ∗ OptDirReady block (p + 56#64) ∗ ChainEpochReadySlice block (p + 112#64) n := Entails.refl _

set_option hygiene false in
local macro "v5_vec_dispatch " lst:term "," cap:ident "," buf:ident "," elemSz:term ","
    hle:term "," hR:ident "," hJoin:ident "," loopApp:term : tactic =>
  `(tactic| (
    cases _hlst : $lst with
    | nil =>
      have _hle := $hle; rw [_hlst] at _hle; simp only [List.length_nil]
      (v5_ipm_do prog_steps_block)
      by_cases _hc : $cap = 0
      · subst _hc; simp only [↓reduceIte]
        ipm goal apply by $hJoin; simp only [_hlst, List.length_nil, ↓reduceIte]; ipm frame!
      · simp only [_hc, ↓reduceIte, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
        try dsimp only [DropSliceReady]
        try dsimp only [ChainEpochReadySlice]
        ipm have [_hemp, [_hbu, _hblk]] from hyp $hR; ipm ctx clear [_hemp]
        ipm have _hbuB consuming _hbu by AtomSep.bupd_intro _
        ipm goal apply by $hJoin; simp only [_hlst, List.length_nil, _hc, ↓reduceIte]
        ipm frame; dsimp only [UninitBupd]; ipm goal exact _hbuB
    | cons _x0 _xs =>
      have _hle := $hle; rw [_hlst] at _hle; simp only [List.length_cons] at _hle
      have _hc : $cap ≠ 0 := by omega
      simp only [_hc, ↓reduceIte]; dsimp only [List.length_cons]
      ipm have [_hsl, [_hrem, _hblk]] from hyp $hR
      (v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_ne_zero_false (Nat.succ_ne_zero _) (by omega)))
      (v5_ipm_do prog_steps_block)
      ipm goal apply by $loopApp _xs.length $buf (by omega) (by omega)
      ipm frame; ipm intro [_huUsed, _hheap]
      ipm have _hremB consuming _hrem by AtomSep.bupd_intro _
      ipm have _huBuf consuming [_huUsed, _hremB] by
        bupd_uninit_merge $buf ((_xs.length + 1) * $elemSz) (($cap - (_xs.length + 1)) * $elemSz)
      rw [show (_xs.length + 1) * $elemSz + ($cap - (_xs.length + 1)) * $elemSz = $cap * $elemSz by omega]
      ipm goal apply by $hJoin; simp only [_hlst, List.length_cons, _hc, ↓reduceIte]
      ipm frame; dsimp only [UninitBupd]; ipm goal exact _huBuf))

private theorem optEpochDir_to_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (opt : Option CryptoVerification.LibsignalSpqrV1.EpochDirectionPB) :
    OptEpochDirectionPBOwn m.Block p .full opt ⊢ |==> OptDirReady m.Block p := by
  cases opt with
  | none =>
    ipm enter as h; ipm ctx unfold [OptEpochDirectionPBOwn]
    ipm have exists tail, [pure hp, [hn, ht]] from hyp h; rcases hp with ⟨_, hl⟩
    ipm update intro; dsimp only [OptDirReady]; ipm goal left; ipm goal exists tail
    ipm goal split; · exact hl
    ipm frame!
  | some dd =>
    ipm enter as h; ipm ctx unfold [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
    ipm have exists dpad, [pure hp, [hnext, [hprev, [hctr, hpad]]]] from hyp h; rcases hp with ⟨_, hdpad⟩
    ipm update hs0 consuming hnext by byteVecOwn_to_dropSlotReady m p dd.next
    ipm update hs1 consuming hprev by byteVecOwn_to_dropSlotReady m (p + 24#64) dd.prev
    have hd8 := pair_u32_pad4_to_uninit8 (p + 48#64) dd.ctr dpad hdpad
    rw [show (p + 48#64) + 4#64 = p + 52#64 by bv_omega] at hd8
    ipm have hu8 consuming [hctr, hpad] by hd8
    ipm update intro; dsimp only [OptDirReady]; ipm goal right; ipm frame!

private theorem chainEpochPBSlice_to_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : ∀ (basePtr : BitVec 64) (es : List ChainEpochPB),
      ChainEpochPBSliceOwn m.Block basePtr .full es ⊢ |==> ChainEpochReadySlice m.Block basePtr es.length
  | _, [] => by dsimp only [ChainEpochPBSliceOwn, List.length_nil, ChainEpochReadySlice]; exact AtomSep.bupd_intro _
  | p, e :: rest => by
    ipm enter as h; dsimp only [ChainEpochPBSliceOwn, List.length_cons, ChainEpochReadySlice]
    ipm have [hce, hrest] from hyp h; ipm ctx unfold [ChainEpochPBOwn]; ipm have [pure _, [hsend, hrecv]] from hyp hce
    ipm update hs consuming hsend by optEpochDir_to_ready m p e.send
    ipm update hr consuming hrecv by optEpochDir_to_ready m (p + 56#64) e.recv
    ipm update hrestR consuming hrest by chainEpochPBSlice_to_ready m (p + 112#64) rest
    ipm update intro; ipm frame!

private theorem drop_pb_chain_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (ptr bufPtr lenWord elemPtr : BitVec 64) :
    (OptDirReady m.Block elemPtr ∗ OptDirReady m.Block (elemPtr + 56#64) ∗ m.Heap pa sa ∗
      ((|==> ptsToUninit elemPtr 112 ∗ m.Heap pa sa) -∗
        (chainCtx m pa sa ab ptr).wpBlk 2 [.int .w64 ptr, .int .w64 bufPtr, .int .w64 lenWord, .int .w64 (elemPtr + 56#64)])) ⊢
    (chainCtx m pa sa ab ptr).wpBlk 3 [.int .w64 ptr, .int .w64 bufPtr, .int .w64 lenWord, .int .w64 (elemPtr + 56#64)] := by
  let hDealloc (req : Nat) := dropExt_dealloc m pa sa (pl.atomAddr dropPbChainAtom.id) false req
  let args : List Val := [.int .w64 ptr, .int .w64 bufPtr, .int .w64 lenWord, .int .w64 (elemPtr + 56#64)]
  have hBlk8 : (|==> ptsToUninit elemPtr 56 ∗ OptDirReady m.Block (elemPtr + 56#64) ∗ m.Heap pa sa ∗
      ((|==> ptsToUninit elemPtr 112 ∗ m.Heap pa sa) -∗ (chainCtx m pa sa ab ptr).wpBlk 2 args)) ⊢
      (chainCtx m pa sa ab ptr).wpBlk 8 args := by
    ipm enter as [huSend, [hrecv, [hheap, hk]]]
    ipm have (hNone | [hs0, [hs1, hu8]]) consuming hrecv by optDirReady_open m.Block (elemPtr + 56#64)
    · ipm have exists tail, [pure hl, [hn, ht]] from hyp hNone
      v5_ipm_do (prog_steps_block; prog_branch_true by decide)
      ipm have huRecv consuming [hn, ht] by niche_to_uninit (elemPtr + 56#64) 56 48 (by omega) tail hl
      ipm have hu112 consuming [huSend, huRecv] by bupd_uninit_merge elemPtr 56 56
      ipm goal apply hyp hk; ipm frame!
    · rw [show (elemPtr + 56#64) + 24#64 = elemPtr + 80#64 by bv_omega,
          show (elemPtr + 56#64) + 48#64 = elemPtr + 104#64 by bv_omega]
      ipm have exists cap0, exists buf0, exists len0,
        [pure hp0, [hcap0, [hbuf0, [hlen0, htail0]]]] consuming hs0 by dropSlotReady_open_off m.Block 1 elemPtr 56
      rcases hp0 with ⟨_, hcap0_63, _, _⟩
      v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_add1_eq_false hcap0_63)
      have hBlk11 : (|==> ptsToUninit elemPtr 56 ∗ |==> ptsToUninit (elemPtr + 56#64) 24 ∗
          DropSlotReady m.Block 1 (elemPtr + 80#64) ∗ |==> ptsToUninit (elemPtr + 104#64) 8 ∗ m.Heap pa sa ∗
          ((|==> ptsToUninit elemPtr 112 ∗ m.Heap pa sa) -∗ (chainCtx m pa sa ab ptr).wpBlk 2 args)) ⊢
          (chainCtx m pa sa ab ptr).wpBlk 11 args := by
        ipm enter as [huSend, [huR0, [hs1, [hu8, [hheap, hk]]]]]
        v5_drop_ready hs1, elemPtr, 80, hDealloc, huR1, (
          ipm have huR01 consuming [huR0, huR1] by bupd_uninit_merge_off elemPtr 56 24 24
          ipm have huRecv consuming [huR01, hu8] by bupd_uninit_merge_off elemPtr 56 48 8
          ipm have hu112 consuming [huSend, huRecv] by bupd_uninit_merge elemPtr 56 56
          ipm goal apply hyp hk; ipm frame!)
      v5_slot_branch cap0, hcap0_63, htail0, hDealloc, cap0,
        (ipm have huR0 consuming [hcap0, hbuf0, hlen0] by vecHdr24_to_uninit_off elemPtr 56 _ buf0 len0),
        (ipm goal apply by hBlk11; ipm frame!)
  ipm enter as [hsend, [hrecv, [hheap, hk]]]
  ipm have (hNone | [hs0, [hs1, hu8]]) consuming hsend by optDirReady_open m.Block elemPtr
  · ipm have exists tail, [pure hl, [hn, ht]] from hyp hNone
    v5_ipm_do (prog_steps_block; prog_branch_true by decide)
    ipm have huSend consuming [hn, ht] by niche_to_uninit elemPtr 56 48 (by omega) tail hl
    ipm goal apply by hBlk8; ipm frame!
  · ipm have exists cap0, exists buf0, exists len0,
      [pure hp0, [hcap0, [hbuf0, [hlen0, htail0]]]] consuming hs0 by dropSlotReady_open m.Block 1 elemPtr
    rcases hp0 with ⟨_, hcap0_63, _, _⟩
    v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_add1_eq_false hcap0_63)
    have hBlk6 : (|==> ptsToUninit elemPtr 24 ∗ DropSlotReady m.Block 1 (elemPtr + 24#64) ∗
        |==> ptsToUninit (elemPtr + 48#64) 8 ∗ OptDirReady m.Block (elemPtr + 56#64) ∗ m.Heap pa sa ∗
        ((|==> ptsToUninit elemPtr 112 ∗ m.Heap pa sa) -∗ (chainCtx m pa sa ab ptr).wpBlk 2 args)) ⊢
        (chainCtx m pa sa ab ptr).wpBlk 6 args := by
      ipm enter as [huS0, [hs1, [hu8, [hrecv, [hheap, hk]]]]]
      v5_drop_ready hs1, elemPtr, 24, hDealloc, huS1, (
        ipm have huS01 consuming [huS0, huS1] by bupd_uninit_merge elemPtr 24 24
        ipm have huSend consuming [huS01, hu8] by bupd_uninit_merge elemPtr 48 8
        ipm goal apply by hBlk8; ipm frame!)
    v5_slot_branch cap0, hcap0_63, htail0, hDealloc, cap0,
      (ipm have huS0 consuming [hcap0, hbuf0, hlen0] by vecHdr24_to_uninit elemPtr _ buf0 len0),
      (ipm goal apply by hBlk6; ipm frame!)

private theorem drop_pb_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64) (ptr bufPtr : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64), n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 112 ≤ 2 ^ 64 →
      (ChainEpochReadySlice m.Block elemPtr (n + 1) ∗ m.Heap pa sa ∗
        ((|==> ptsToUninit elemPtr ((n + 1) * 112) ∗ m.Heap pa sa) -∗
          (chainCtx m pa sa ab ptr).wpBlk 13 [.int .w64 ptr, .int .w64 bufPtr])) ⊢
      (chainCtx m pa sa ab ptr).wpBlk 3 [.int .w64 ptr, .int .w64 bufPtr,
        .int .w64 (BitVec.ofNat 64 (n + 1)), .int .w64 (elemPtr + 56#64)] := by
  intro n; induction n with
  | zero =>
    intro elemPtr _ _; ipm enter as [hsl, [hheap, hk]]
    ipm have [hs, [hr, hnil]] consuming hsl by chainEpochReadySlice_cons m.Block elemPtr 0
    ipm ctx clear [hnil]
    ipm goal apply by drop_pb_chain_iter m pa sa ab ptr bufPtr 1#64 elemPtr
    ipm frame; ipm intro [hu112, hheap]; v5_ipm_do prog_steps_block
    ipm goal apply hyp hk; ipm frame!
  | succ k ih =>
    intro elemPtr hlen hbnd; ipm enter as [hsl, [hheap, hk]]
    ipm have [hs, [hr, hrest]] consuming hsl by chainEpochReadySlice_cons m.Block elemPtr (k + 1)
    ipm goal apply by drop_pb_chain_iter m pa sa ab ptr bufPtr (BitVec.ofNat 64 (k + 2)) elemPtr
    ipm frame; ipm intro [hu112, hheap]
    v5_ipm_do (prog_steps_block; prog_branch_false by exact ne_one_eq_false (by omega) hlen)
    rw [ofNat64_sub_one (n := k + 2) (by omega) (by omega),
        show elemPtr + 168#64 = (elemPtr + 112#64) + 56#64 by bv_omega]
    ipm goal apply by ih (elemPtr + 112#64) (by omega) (elemPtr_step_bnd elemPtr 112 (k + 1) hbnd)
    ipm frame; ipm intro [huRest, hheap]
    ipm have huAll consuming [hu112, huRest] by bupd_uninit_merge elemPtr 112 ((k + 1) * 112)
    rw [show 112 + (k + 1) * 112 = (k + 2) * 112 by omega]; ipm goal apply hyp hk; ipm frame!

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<pqrpb::Chain>` (`0x50` B). -/
theorem drop_pb_chain_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : ChainPB) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPbChainAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x50 (ChainPBOwn m.Block ptr .full pb)
        physAvail slotsAvail (48 + deallocSN)) := by
  v5_drop_glue_start dropPbChainAtom, cliSpqrDropPbChain_l2, cliSpqrDropPbChain_lowerSoundWith,
    0x50, 48, (ChainPBOwn m.Block ptr .full pb)
  let hDealloc (req : Nat) := dropExt_dealloc m physAvail slotsAvail (pl.atomAddr dropPbChainAtom.id) false req
  let hDeallocB (req : Nat) := dropExt_dealloc m physAvail slotsAvail (pl.atomAddr dropPbChainAtom.id) true req
  ipm enter as [hown, hheap]; ipm ctx unfold [ChainPBOwn]
  ipm have exists cap, exists bufPtr,
    [pure hp, [hcap, [hbuf, [hlen, [hlinksBuf, [hnr, [hep0, [hep1, [hpar, hdir]]]]]]]]] from hyp hown
  rcases hp with ⟨_, hlen_le, hcap112, hbufNe, _, hbufBd⟩
  have htail := chainPb_tail32_to_uninit (ptr + 0x30#64) pb.currentEpoch pb.sendEpoch pb.params pb.direction
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by bv_omega,
      show (ptr + 0x30#64) + 16#64 = ptr + 0x40#64 by bv_omega,
      show (ptr + 0x30#64) + 28#64 = ptr + 0x4c#64 by bv_omega] at htail
  ipm have huTail32 consuming [hep0, hep1, hpar, hdir] by htail
  ipm update hsNr consuming hnr by byteVecOwn_to_dropSlotReady m (ptr + 0x18#64) pb.nextRoot
  simp only [↓reduceIte]
  ipm update hlinksR consuming hlinksBuf by buf_to_ready cap (chainEpochPBSlice_to_ready m bufPtr pb.links)
  have hcap63 : cap < 2 ^ 63 := by omega
  v5_ipm_do refine drop_prog_enter rfl fun ab _ => ?_
  have hBlk15 : (|==> ptsToUninit ptr 24 ∗ DropSlotReady m.Block 1 (ptr + 0x18#64) ∗
      |==> ptsToUninit (ptr + 0x30#64) 32 ∗ m.Heap physAvail slotsAvail) ⊢
      (chainCtx m physAvail slotsAvail ab ptr).wpBlk 15 [.int .w64 ptr] := by
    ipm enter as [hu0, [hsNr, [huTail, hheap]]]
    v5_drop_ready_tail hsNr, ptr, 24, hDealloc, hu1, (
      dsimp only [chainCtx, dropCtx, dropPost, matchGprList]
      ipm have hu01 consuming [hu0, hu1] by bupd_uninit_merge ptr 24 24
      ipm have hu80 consuming [hu01, huTail] by bupd_uninit_merge ptr 48 32
      ipm update hu from hyp hu80; ipm update intro; ipm frame!)
  have hBlk13 : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.links.length) ∗
      (if cap = 0 then emp else UninitBupd bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112)) ∗
      DropSlotReady m.Block 1 (ptr + 0x18#64) ∗ |==> ptsToUninit (ptr + 0x30#64) 32 ∗
      m.Heap physAvail slotsAvail) ⊢
      (chainCtx m physAvail slotsAvail ab ptr).wpBlk 13 [.int .w64 ptr, .int .w64 bufPtr] := by
    ipm enter as [hcap, [hbuf, [hlen, [hAll, [hsNr, [huTail, hheap]]]]]]
    v5_slot_branch cap, hcap63, hAll, hDeallocB, (cap * 112),
      (ipm have hu0 consuming [hcap, hbuf, hlen] by
        vecHdr24_to_uninit ptr _ bufPtr (BitVec.ofNat 64 pb.links.length)),
      (ipm goal apply by hBlk15; ipm frame!)
  v5_vec_dispatch pb.links, cap, bufPtr, 112, hlen_le, hlinksR, hBlk13,
    (drop_pb_chain_loop m physAvail slotsAvail ab ptr bufPtr)

/-! ## 4. `drop_in_place<Option<pqrpb::PolynomialEncoder>>` (`dropOptPbPolyEncoderAtom`) -/

set_option hygiene false in
local macro "v5_nested_vec_loop " exitBlk:term "," exitArgs:term "," joinBlk:term "," joinArgs:term : tactic =>
  `(tactic| (
    let hDealloc (req : Nat) :=
      dropExt_dealloc m pa sa (pl.atomAddr dropOptPbPolyEncoderAtom.id) false req
    intro n; induction n with
    | zero =>
      intro elemPtr _ _; ipm enter as [hsl, [hheap, hk]]
      ipm have [hslot, hnil] consuming hsl by dropSliceReady_cons m.Block 1 elemPtr 0
      ipm ctx clear [hnil]
      v5_drop_ready0 hslot, elemPtr, hDealloc, hu0,
        ((v5_ipm_do prog_steps_block); simp only [Nat.zero_add, Nat.one_mul]; ipm goal apply hyp hk; ipm frame!)
    | succ k ih =>
      intro elemPtr hlen hbnd; ipm enter as [hsl, [hheap, hk]]
      ipm have [hslot, hrest] consuming hsl by dropSliceReady_cons m.Block 1 elemPtr (k + 1)
      have hJoin : (|==> ptsToUninit elemPtr 24 ∗ DropSliceReady m.Block 1 (elemPtr + 24#64) (k + 1) ∗
          m.Heap pa sa ∗
          ((|==> ptsToUninit elemPtr ((k + 2) * 24) ∗ m.Heap pa sa) -∗
            (peCtx m pa sa ab ptr).wpBlk $exitBlk $exitArgs)) ⊢
          (peCtx m pa sa ab ptr).wpBlk $joinBlk $joinArgs := by
        ipm enter as [hu0, [hrest, [hheap, hk]]]
        v5_ipm_do (prog_steps_block; prog_branch_false by exact ne_one_eq_false (by omega) hlen)
        rw [ofNat64_sub_one (n := k + 2) (by omega) (by omega),
            show elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 by bv_omega]
        ipm goal apply by ih (elemPtr + 24#64) (by omega) (elemPtr_step_bnd elemPtr 24 (k + 1) hbnd)
        ipm frame; ipm intro [huRest, hheap]
        ipm have huAll consuming [hu0, huRest] by bupd_uninit_merge elemPtr 24 ((k + 1) * 24)
        rw [show 24 + (k + 1) * 24 = (k + 2) * 24 by omega]; ipm goal apply hyp hk; ipm frame!
      v5_drop_ready0 hslot, elemPtr, hDealloc, hu0, (ipm goal apply by hJoin; ipm frame!)))

private theorem drop_poly_enc_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64) (cap0 ptr buf0 : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64),
      n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 24 ≤ 2 ^ 64 →
      (DropSliceReady m.Block 1 elemPtr (n + 1) ∗ m.Heap pa sa ∗
        ((|==> ptsToUninit elemPtr ((n + 1) * 24) ∗ m.Heap pa sa) -∗
          (peCtx m pa sa ab ptr).wpBlk 6 [.int .w64 cap0, .int .w64 ptr, .int .w64 buf0])) ⊢
      (peCtx m pa sa ab ptr).wpBlk 4 [.int .w64 cap0, .int .w64 ptr, .int .w64 buf0,
        .int .w64 (BitVec.ofNat 64 (n + 1)), .int .w64 (elemPtr + 8#64)] := by
  v5_nested_vec_loop 6, [.int .w64 cap0, .int .w64 ptr, .int .w64 buf0],
    3, [.int .w64 cap0, .int .w64 ptr, .int .w64 buf0, .int .w64 (BitVec.ofNat 64 (k + 2)), .int .w64 (elemPtr + 8#64)]

private theorem drop_poly_enc_polys_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) (ab : AllocaId → BitVec 64) (ptr buf1 : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64),
      n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 24 ≤ 2 ^ 64 →
      (DropSliceReady m.Block 1 elemPtr (n + 1) ∗ m.Heap pa sa ∗
        ((|==> ptsToUninit elemPtr ((n + 1) * 24) ∗ m.Heap pa sa) -∗
          (peCtx m pa sa ab ptr).wpBlk 13 [.int .w64 ptr, .int .w64 buf1])) ⊢
      (peCtx m pa sa ab ptr).wpBlk 11 [.int .w64 (BitVec.ofNat 64 (n + 1)), .int .w64 ptr, .int .w64 buf1,
        .int .w64 (elemPtr + 8#64)] := by
  v5_nested_vec_loop 13, [.int .w64 ptr, .int .w64 buf1],
    10, [.int .w64 (BitVec.ofNat 64 (k + 2)), .int .w64 ptr, .int .w64 buf1, .int .w64 (elemPtr + 8#64)]

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::PolynomialEncoder>>` (`0x38` B). -/
theorem drop_opt_pb_poly_encoder_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option PolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x38
        (OptPolyEncoderPBOwn m.Block ptr .full opt) physAvail slotsAvail (64 + deallocSN)) := by
  v5_drop_glue_start dropOptPbPolyEncoderAtom, cliSpqrDropOptPbPolyEnc_l2,
    cliSpqrDropOptPbPolyEnc_lowerSoundWith, 0x38, 64, (OptPolyEncoderPBOwn m.Block ptr .full opt)
  let hDeallocB (req : Nat) := dropExt_dealloc m physAvail slotsAvail (pl.atomAddr dropOptPbPolyEncoderAtom.id) true req
  cases opt with
  | none => v5_drop_niche_none 0x38, 48
  | some pb =>
    ipm enter as [hown, hheap]
    ipm ctx unfold [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
    ipm have exists pad, [pure hp56, [hpts, [hpolys, [hidx, hpadP]]]] from hyp hown; rcases hp56 with ⟨_, hpad⟩
    ipm ctx unfold [SpqrNestedByteVecOwn]
    ipm have exists cap0, exists buf0, [pure hp0, [hcap0, [hbuf0, [hlen0, hptsBuf]]]] from hyp hpts
    rcases hp0 with ⟨_, hle0, hc24_0, hne0, _, hbd0⟩
    ipm have exists cap1, exists buf1, [pure hp1, [hcap1, [hbuf1, [hlen1, hpolysBuf]]]] from hyp hpolys
    rcases hp1 with ⟨_, hle1, hc24_1, hne1, _, hbd1⟩
    rw [show (ptr + 0x18#64) + 8#64 = ptr + 32#64 by bv_omega,
        show (ptr + 0x18#64) + 16#64 = ptr + 40#64 by bv_omega]
    have hidx8 := pair_u32_pad4_to_uninit8 (ptr + 0x30#64) (pbToProtoPolyEncoder pb).idx pad hpad
    rw [show (ptr + 0x30#64) + 4#64 = ptr + 0x34#64 by bv_omega] at hidx8
    ipm have huIdx8 consuming [hidx, hpadP] by hidx8
    simp only [↓reduceIte]
    ipm update hptsR consuming hptsBuf by buf_to_ready cap0 (byteVecSliceOwn_to_dropSliceReady m buf0 _)
    ipm update hpolysR consuming hpolysBuf by buf_to_ready cap1 (byteVecSliceOwn_to_dropSliceReady m buf1 _)
    v5_ipm_do refine drop_prog_enter rfl fun ab _ => ?_
    have hcap0_63 : cap0 < 2 ^ 63 := by omega
    have hcap1_63 : cap1 < 2 ^ 63 := by omega
    have hBlk13 : (|==> ptsToUninit ptr 24 ∗ |==> ptsToUninit (ptr + 0x30#64) 8 ∗
        ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ptr + 32#64) .full buf1 ∗
        ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length) ∗
        (if cap1 = 0 then emp else UninitBupd buf1 (cap1 * 24) ∗ m.Block buf1 (cap1 * 24)) ∗
        m.Heap physAvail slotsAvail) ⊢ (peCtx m physAvail slotsAvail ab ptr).wpBlk 13 [.int .w64 ptr, .int .w64 buf1] := by
      ipm enter as [hu0, [huIdx8, [hcap1, [hbuf1, [hlen1, [hpolysAll, hheap]]]]]]
      v5_tail_slot_branch cap1, hcap1_63, hpolysAll, hDeallocB, (cap1 * 24),
        (ipm have hu1 consuming [hcap1, hbuf1, hlen1] by
          vecHdr24_to_uninit_off ptr 24 _ buf1 (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length)),
        (dsimp only [peCtx, dropCtx, dropPost, matchGprList]
         ipm have hu01 consuming [hu0, hu1] by bupd_uninit_merge ptr 24 24
         ipm have hu56 consuming [hu01, huIdx8] by bupd_uninit_merge ptr 48 8
         ipm update hu from hyp hu56; ipm update intro; ipm frame!)
    have hBlk8 : (|==> ptsToUninit ptr 24 ∗ |==> ptsToUninit (ptr + 0x30#64) 8 ∗
        ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ptr + 32#64) .full buf1 ∗
        ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length) ∗
        (if cap1 = 0 then emp else DropSliceReady m.Block 1 buf1 (pbToProtoPolyEncoder pb).polys.length ∗
          ptsToUninit (buf1 + BitVec.ofNat 64 ((pbToProtoPolyEncoder pb).polys.length * 24))
            ((cap1 - (pbToProtoPolyEncoder pb).polys.length) * 24) ∗ m.Block buf1 (cap1 * 24)) ∗
        m.Heap physAvail slotsAvail) ⊢ (peCtx m physAvail slotsAvail ab ptr).wpBlk 8 [.int .w64 ptr] := by
      ipm enter as [hu0, [huIdx8, [hcap1, [hbuf1, [hlen1, [hpolysR, hheap]]]]]]
      v5_vec_dispatch (pbToProtoPolyEncoder pb).polys, cap1, buf1, 24, hle1, hpolysR, hBlk13,
        (drop_poly_enc_polys_loop m physAvail slotsAvail ab ptr buf1)
    have hBlk6 : (ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (ptr + 8#64) .full buf0 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length) ∗
        (if cap0 = 0 then emp else UninitBupd buf0 (cap0 * 24) ∗ m.Block buf0 (cap0 * 24)) ∗
        |==> ptsToUninit (ptr + 0x30#64) 8 ∗ ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ptr + 32#64) .full buf1 ∗
        ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length) ∗
        (if cap1 = 0 then emp else DropSliceReady m.Block 1 buf1 (pbToProtoPolyEncoder pb).polys.length ∗
          ptsToUninit (buf1 + BitVec.ofNat 64 ((pbToProtoPolyEncoder pb).polys.length * 24))
            ((cap1 - (pbToProtoPolyEncoder pb).polys.length) * 24) ∗ m.Block buf1 (cap1 * 24)) ∗
        m.Heap physAvail slotsAvail) ⊢
        (peCtx m physAvail slotsAvail ab ptr).wpBlk 6 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 ptr, .int .w64 buf0] := by
      ipm enter as [hcap0, [hbuf0, [hlen0, [hptsAll, [huIdx8, [hcap1, [hbuf1, [hlen1, [hpolysR, hheap]]]]]]]]]
      v5_slot_branch cap0, hcap0_63, hptsAll, hDeallocB, (cap0 * 24),
        (ipm have hu0 consuming [hcap0, hbuf0, hlen0] by
          vecHdr24_to_uninit ptr _ buf0 (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length)),
        (ipm goal apply by hBlk8; ipm frame!)
    v5_ipm_do (prog_steps_block; prog_branch_false by exact cap_add1_eq_false hcap0_63)
    v5_vec_dispatch (pbToProtoPolyEncoder pb).pts, cap0, buf0, 24, hle0, hptsR, hBlk6,
      (drop_poly_enc_pts_loop m physAvail slotsAvail ab (BitVec.ofNat 64 cap0) ptr buf0)

end LibsignalBinary.Proofs.Cli.SpqrSendDropPb
