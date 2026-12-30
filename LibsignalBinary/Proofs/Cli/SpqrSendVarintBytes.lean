/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrRatchetBytesEncRepDecomp
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR Pre-Reserved `prost::encoding::bytes::encode_repeated` (`Cli.SpqrSendVarintBytes`)

Delegates shared arithmetic/slice/ownership helpers to `LibsignalBinary.Proofs.Spqr.ProtoVarintBytes`
and proves the `0-sorry` pre-reserved `AbiCallOk` contract `ratchet_bytes_encode_repeated_cap_atom_ok`
(`prostBytesEncodeRepeatedCapSpec`) for `ratchetBytesEncodeRepeatedAtom` (`59i`) via
**ProofLib V5** (`ProofLib.Arm64.V5`, Tier-0 `MidProg`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit Reaches regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr aapcs64GprVals)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeBytesUncond encodeRepeatedBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx ratchetEncodeVarintAtom ratchetBytesEncodeRepeatedAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn SpqrByteVecSliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec uninit_split_at encodeVarint_len_pos ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (latch_sub24_eq latch_beq24_iff next_slice_bound)
open GeneratedLean.VDec.CliV5SpqrRatchetBytesEncRepDecomp (cliSpqrRatchetBytesEncRep_ccTable cliSpqrRatchetBytesEncRep_hints cliSpqrRatchetBytesEncRep_l2 cliSpqrRatchetBytesEncRep_lowerSoundWith)

/-! ## 1. `AbiSpec` Contract, `memcpy` Extraction, & Delegated Pure/Ownership Helpers -/

/-- Pre-reserved `bytes::encode_repeated(tag @ w0, slicePtr @ x1, sliceLen @ x2, vecPtr @ x3)`. -/
@[expose] def prostBytesEncodeRepeatedCapSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 vss.length ∧
      rb.x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
      bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
    SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecSliceOwn block slicePtr dq vss ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss)

#derive_abi_frames prostBytesEncodeRepeatedCapSpec

theorem ctx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx CoinsCodeCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_ofNat_eq_zero_iff hn

theorem bv64_ofNat_ne_zero_iff {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n != 0#64) = true ↔ 1 ≤ n :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_ofNat_ne_zero_iff hn

theorem key_orr_eq {x0 : BitVec 64} {tag : BitVec 32} (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.key_orr_eq htag

theorem bv64_sub_lt_iff {used cap vlen : Nat} (hle : used ≤ cap) (hcap63 : cap < 2 ^ 63) (hv63 : vlen < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 vlen) ↔ cap < used + vlen :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_sub_lt_iff hle hcap63 hv63

theorem bv64_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.bv64_add_ofNat a b

theorem reaches_perm_after_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post) (hperm : A ∗ B ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.reaches_perm_after_2 hk hperm

/-- Tail of a `SpqrByteVecOwn` element (opaque to `sym_steps` so `if` is not expanded). -/
@[expose] def VecElemTail (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if vCap = 0 then emp
  else ptsTo vPtr dq v ∗
    (if dq = .full then ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap else emp)

/-- Extra ownership tail after `ptsTo vPtr dq v` inside `VecElemTail`. -/
@[expose] def VecElemExtra (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if dq = .full then ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap else emp

theorem unpack_vec_elem (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (v : List (BitVec 8)) :
    SpqrByteVecOwn block p dq v =
      (∃ₛ vCap : Nat, ∃ₛ vPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧ vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗ VecElemTail block vPtr dq vCap v) := rfl

theorem vecElemTail_pos (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) (hpos : 1 ≤ vCap) :
    VecElemTail block vPtr dq vCap v = (ptsTo vPtr dq v ∗ VecElemExtra block vPtr dq vCap v) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.vecElemTail_pos block vPtr dq vCap v hpos

theorem pack_vec_elem (block : BitVec 64 → Nat → SepProp)
    (p vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hv_le : v.length ≤ vCap) (hv63 : vCap < 2 ^ 63)
    (hvNe : vPtr ≠ 0#64) (hvBd : vPtr.toNat + vCap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗ VecElemTail block vPtr dq vCap v) ⊢
    SpqrByteVecOwn block p dq v :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.pack_vec_elem block p vPtr dq vCap v hp24 hv_le hv63 hvNe hvBd

theorem pack_byteVecCapOwn (vecPtr bufPtr : BitVec 64) (cap : Nat) (fullBs : List (BitVec 8))
    (hpos : 1 ≤ cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : fullBs.length ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
      ptsTo bufPtr .full fullBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length)) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap fullBs :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytes.pack_byteVecCapOwn vecPtr bufPtr cap fullBs hpos hvec24 hlen h63 hne hbd

/-! ## 2. Pre-Reserved `bytes::encode_repeated` via ProofLib V5 (`MidProg`) -/

private def encodeVarintV4Spec (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (val : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun
      | [x0, x1] =>
        ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun
      | [dst, src, len] =>
        ⌜srcBs.length = len.toNat ∧ dst.toNat + srcBs.length ≤ 2 ^ 64 ∧
          src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def encRepStackOf : SymId → Nat | 3 => 128 | _ => 48

private def encRepExt (pl : LinkPlacement) (vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) : Arm64EnvCtx where
  symAddr
    | 0 => pl.symAddr "memcpy"
    | 1 => pl.atomAddr ratchetEncodeVarintAtom.id
    | 2 => pl.atomAddr LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
    | 3 => pl.atomAddr ratchetBytesEncodeRepeatedAtom.id
    | _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ srcBs, spec = memcpyV4Spec dq srcBs) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ val curBs, spec = encodeVarintV4Spec vecPtr bufPtr cap val curBs)
  callsInd := fun _ _ _ => False
  callConvs := cliSpqrRatchetBytesEncRep_ccTable

private def encRepProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := cliSpqrRatchetBytesEncRep_l2, cc := 0
      abPred := FrameChunksAbLayout cliSpqrRatchetBytesEncRep_hints.frameSize
        cliSpqrRatchetBytesEncRep_hints.chunks }

private theorem encRepExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ExtSound onExit ctx (encRepExt pl vecPtr bufPtr dq cap) encRepStackOf .sysv := by
  intro _ _ _ _ _ hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, srcBs, rfl⟩ | ⟨rfl, rfl, val, curBs, rfl⟩
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1) (stackNeed := 48)
      (by simp [memcpyUninitSpec])
      (fun rb => by
        dsimp only [memcpyUninitSpec]
        change (⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + srcBs.length ≤ 2 ^ 64 ∧
          rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 srcBs.length ∗ ptsTo rb.x1 dq srcBs) ⊢ _
        ipm enter as [pure hp, hu, hs]; rcases hp with ⟨hlen, _, _⟩; rw [← hlen]; ipm frame!)
      (fun _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (ctx_memcpy_uninit_ok (onExit := onExit) dq srcBs hpl hctx)
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    have hvarint : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl :=
      Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 2) (nRets := 1) (stackNeed := 48)
      (by simp [prostEncodeVarintCapSpec])
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (ratchet_encode_varint_cap_code_ok (onExit := onExit) val vecPtr bufPtr cap curBs hvarint)

private theorem encRepLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ProgLinked onExit ctx encRepProg (encRepExt pl vecPtr bufPtr dq cap) encRepStackOf .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetBytesEncodeRepeatedAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded ratchetBytesEncodeRepeatedAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers ratchetBytesEncodeRepeatedAtom.id))
  refine arm64ProgLinked_add (arm64ProgLinked_empty (encRepExtSound vecPtr bufPtr dq cap hpl hctx))
    (by rfl) fun envCtx _ _ _ hFn => ?_
  refine cliSpqrRatchetBytesEncRep_lowerSoundWith onExit pl ctx envCtx 48 (fun _ => 48) hcode hven
    (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [cliSpqrRatchetBytesEncRep_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl <;>
    exact ⟨rfl, by
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] at *
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      first | exact hFn 0 1 calleeCc sig spec hCc hSig hCall
            | exact hFn 1 2 calleeCc sig spec hCc hSig hCall
            | exact hFn 2 1 calleeCc sig spec hCc hSig hCall⟩

private theorem enc_rep_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) :
    let ext := encRepExt pl vecPtr bufPtr dq cap
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := encRepProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliSpqrRatchetBytesEncRep_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    let keyVal := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (curSlicePtr : BitVec 64) (curBs : List (BitVec 8)),
      curSlicePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      curBs.length + (encodeRepeatedBytes tag (v :: vs)).length ≤ cap →
      (SpqrByteVecOwn block curSlicePtr dq v ∗
        SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs ∗
        (∀ₛ rv : BitVec 64,
          (SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeRepeatedBytes tag (v :: vs))) -∗
          post [.int .w64 rv])) ⊢
      bctx.wpBlk 4 [.int .w64 vecPtr, .int .w64 keyVal,
        .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .int .w64 (curSlicePtr + 16#64)] := by
  intro ext bctx keyVal vs
  have hkey_enc : encodeVarint keyVal = encodeKey tag .lengthDelimited := rfl
  generalize hlen : vs.length = n
  induction n using Nat.strong_induction_on generalizing vs with
  | _ n ih =>
    intro v curSlicePtr curBs hslice_bd hfit
    have hfit_split : curBs.length + (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length + v.length ≤ cap := by
      simp only [encodeRepeatedBytes, List.foldr_cons, encodeBytesUncond, List.length_append, Nat.add_assoc] at hfit
      omega
    rw [unpack_vec_elem]
    ipm enter as [exists vCap, exists vPtr, [pure hv, hvCap, hvPtr, hvLen, hvTail], hsl, hcapOwn, hk]
    rcases hv with ⟨hv24, hv_le, hv63, hvNe, hvBd⟩
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_ext_call! (Or.inr ⟨rfl, rfl, keyVal, curBs, rfl⟩ : ext.calls 1 2 _) => _r1
    · exact ⟨rfl, rfl, by rw [hkey_enc]; omega⟩
    change (SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeVarint keyVal) ∗ _) ⊢ _
    prog_steps_block
    prog_ext_call! (Or.inr ⟨rfl, rfl, BitVec.ofNat 64 v.length, curBs ++ encodeVarint keyVal, rfl⟩ : ext.calls 1 2 _) => r2
    · exact ⟨rfl, rfl, by simp only [List.length_append, hkey_enc]; omega⟩
    generalize hmid_def : (curBs ++ encodeVarint keyVal) ++ encodeVarint (BitVec.ofNat 64 v.length) = midBs
    have hmid_len : midBs.length = curBs.length + (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length := by
      simp [← hmid_def, hkey_enc, List.length_append, Nat.add_assoc]
    have hnext_eq : midBs ++ v = curBs ++ encodeBytesUncond tag v := by
      simp [← hmid_def, hkey_enc, encodeBytesUncond, List.append_assoc]
    have hpos_cap : 1 ≤ cap := by have := encodeVarint_len_pos (BitVec.ofNat 64 v.length); omega
    rw [ite_eq_right (by omega : cap ≠ 0)]
    ipm enter as [[pure hmb, hmCap, hmPtr, hmLen, hmBs, hmUn], _, [[[[hvCap, hvPtr], hvLen], hvTail], hsl], hk]
    rcases hmb with ⟨hvec24, hmid_le, hcap63, hbufNe, hbufBd⟩
    have hblk3 : ∀ retVal : BitVec 64,
        (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (curBs ++ encodeBytesUncond tag v).length) ∗
          ptsTo bufPtr .full (curBs ++ encodeBytesUncond tag v) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs ++ encodeBytesUncond tag v).length)
            (cap - (curBs ++ encodeBytesUncond tag v).length) ∗
          ptsToU64 curSlicePtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (curSlicePtr + 8#64) dq vPtr ∗
          ptsToU64 (curSlicePtr + 16#64) dq (BitVec.ofNat 64 v.length) ∗
          VecElemTail block vPtr dq vCap v ∗ SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
          (∀ₛ rv : BitVec 64,
            (SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ∗
              SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeRepeatedBytes tag (v :: vs))) -∗
            post [.int .w64 rv])) ⊢
        if (BitVec.ofNat 64 (24 * (v :: vs).length) == 24#64) = true then
          bctx.wpBlk 9 [.int .w64 retVal]
        else
          bctx.wpBlk 4 [.int .w64 vecPtr, .int .w64 keyVal,
            .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length) - 24#64), .int .w64 (curSlicePtr + 40#64)] := by
      intro retVal
      have hlen_next : (curBs ++ encodeBytesUncond tag v).length ≤ cap := by
        rw [← hnext_eq, List.length_append]; omega
      ipm enter as [hmCap', hmPtr', hmLen', hmBs', hmUn', hvCap', hvPtr', hvLen', hvTail', hsl', hk']
      ipm have hcap' consuming [hmCap', hmPtr', hmLen', hmBs', hmUn'] by
        pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
          hpos_cap hvec24 hlen_next hcap63 hbufNe hbufBd
      ipm have hv' consuming [hvCap', hvPtr', hvLen', hvTail'] by
        pack_vec_elem block curSlicePtr vPtr dq vCap v hv24 hv_le hv63 hvNe hvBd
      cases vs with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one, beq_self_eq_true, ↓reduceIte]
        v5_ipm_do prog_steps
        simp only [encodeRepeatedBytes, List.foldr_cons, List.foldr_nil, List.append_nil]
        ipm have hk'' from hyp hk' with [val retVal]
        ipm goal apply hyp hk''; ipm ctx unfold [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; ipm frame!
      | cons vNext vsRest =>
        have hm_bd : 24 * ((vNext :: vsRest).length + 1) ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hslice_bd ⊢; omega
        have hne24 : (BitVec.ofNat 64 (24 * (v :: vNext :: vsRest).length) == 24#64) = false :=
          Bool.eq_false_iff.mpr fun h => by
            have := (latch_beq24_iff hm_bd).mp (by simpa [List.length_cons] using h); simp at this
        rw [hne24, ite_eq_right Bool.false_ne_true,
            show BitVec.ofNat 64 (24 * (v :: vNext :: vsRest).length) - 24#64 =
              BitVec.ofNat 64 (24 * (vNext :: vsRest).length) from latch_sub24_eq hm_bd,
            show curSlicePtr + 40#64 = (curSlicePtr + 24#64) + 16#64 by bv_omega]
        ipm ctx unfold [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
        ipm have [hvNext, hslRest] from hyp hsl'
        ipm goal apply by (ih vsRest.length (by simp [← hlen]) vsRest rfl vNext (curSlicePtr + 24#64)
          (curBs ++ encodeBytesUncond tag v) (next_slice_bound (by simp) hslice_bd)
          (by simpa [encodeRepeatedBytes, List.length_append, Nat.add_assoc] using hfit))
        ipm frame
        ipm intro pure rv', [hsl'', hcap'']
        simp only [encodeRepeatedBytes, List.foldr_cons, List.append_assoc]
        ipm have hk'' from hyp hk' with [val rv']
        ipm goal apply hyp hk''; ipm ctx unfold [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; ipm frame!
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      simp only [BitVec.ult, decide_eq_false_iff_not]; intro hlt
      have := (bv64_sub_lt_iff hmid_le hcap63 (by omega : v.length < 2 ^ 63)).mp (BitVec.lt_def.mpr hlt)
      omega
    prog_steps_block
    prog_branch
    · next hnz =>
      have hv_pos : 1 ≤ v.length := (bv64_ofNat_ne_zero_iff (by omega : v.length < 2 ^ 64)).mp hnz
      rw [vecElemTail_pos block vPtr dq vCap v (by omega),
          uninit_split_at bufPtr midBs.length v.length cap (by omega) hbufBd]
      prog_steps_block
      prog_ext_call! (Or.inl ⟨rfl, rfl, v, rfl⟩ : ext.calls 0 1 _) => rm
      · exact ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.length < 2 ^ 64)],
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : midBs.length < 2 ^ 64),
                 Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midBs.length < 2 ^ 64)]; omega,
          by omega⟩
      prog_steps_block; prog_steps_block
      rw [show Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 v.length)) =
            leBytes64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 v.length) from rfl,
          bv64_add_ofNat, ← show (curBs ++ encodeBytesUncond tag v).length = midBs.length + v.length by
            rw [← hnext_eq, List.length_append]]
      ipm enter as [hmLen, [hmCopied, hvBs, pure _hrm], _, [[[[[[[[[hmCap, hmPtr], hmBs], hmRem], hvCap], hvPtr], hvLen], hvExtra], hsl], hk]]
      ipm have hmApp := combine [hmBs, hmCopied]; rw [hnext_eq]
      ipm have hvTail' := combine [hvBs, hvExtra]; rw [← vecElemTail_pos block vPtr dq vCap v (by omega)]
      ipm goal apply by (hblk3 rm); ipm frame!
    · next hnz =>
      have hv0 : v.length = 0 := (bv64_ofNat_eq_zero_iff (by omega : v.length < 2 ^ 64)).mp (by simpa using hnz)
      have hm_eq : midBs = curBs ++ encodeBytesUncond tag v := by
        simpa [List.eq_nil_of_length_eq_zero hv0] using hnext_eq
      prog_steps_block; prog_steps_block
      rw [hm_eq]
      ipm enter as [_, [[[[[[[[[[hmCap, hmPtr], hmLen], hmBs], hmUn], hvCap], hvPtr], hvLen], hvTail], hsl], hk]]
      ipm goal apply by (hblk3 r2); ipm frame!

/-- Pre-reserved `prost::encoding::bytes::encode_repeated` (`ratchetBytesEncodeRepeatedAtom`, `59i`). -/
theorem ratchet_bytes_encode_repeated_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetBytesEncodeRepeatedAtom.id) ctx
      (prostBytesEncodeRepeatedCapSpec block tag slicePtr vecPtr bufPtr dq vss cap bs) := by
  let ext := encRepExt pl vecPtr bufPtr dq cap
  refine abiCallOk_of_wpProgCall_gpr (P := encRepProg) (ext := ext) (tp := 0#64)
    (stackOf := encRepStackOf) (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1)
    (encRepLinked vecPtr bufPtr dq cap hpl hctx) (by rfl)
    (by simp [encRepStackOf, prostBytesEncodeRepeatedCapSpec])
    (fun
      | [x0, x1, x2, x3] =>
        ⌜x0.truncate 32 = tag ∧ x1 = slicePtr ∧ x2 = BitVec.ofNat 64 vss.length ∧
          x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
          bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
        SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss))
    (fun _ => by dsimp only [aapcs64GprVals, prostBytesEncodeRepeatedCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostBytesEncodeRepeatedCapSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  ipm enter as [_, hpre]; ipm exit
  prog_inline; intro ab _
  ipm enter as [_, pure hp, hsl, hcapOwn]
  rcases hp with ⟨hx0, hx1, hx2, hx3, _, _, hslice_bd, hfit⟩; subst a1 a2 a3
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [show cliSpqrRatchetBytesEncRep_l2.entry = 0 from rfl]
  cases vss with
  | nil =>
    v5_ipm_do prog_steps
    simp only [encodeRepeatedBytes, List.foldr_nil, List.append_nil, matchGprList]
    ipm frame!
  | cons v0 vsRest =>
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => by
        have := (bv64_ofNat_eq_zero_iff (by omega : (v0 :: vsRest).length < 2 ^ 64)).mp h; simp at this)
    v5_ipm_do prog_steps_block
    have hkey : BitVec.zeroExtend 64 (2#32 ||| BitVec.truncate 32 a0 <<< (3 % 32)) =
        ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
      rw [hx0]; exact congrArg (BitVec.zeroExtend 64) (BitVec.or_comm _ _)
    have hstride : (BitVec.ofNat 64 (v0 :: vsRest).length + BitVec.ofNat 64 (v0 :: vsRest).length <<< 1) <<< 3 =
        BitVec.ofNat 64 (24 * (v0 :: vsRest).length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : (v0 :: vsRest).length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (v0 :: vsRest).length * 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (v0 :: vsRest).length + (v0 :: vsRest).length * 2 < 2 ^ 64)]
      congr 1; omega
    rw [hkey, hstride]
    ipm ctx unfold [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
    ipm have [hv0, hslRest] from hyp hsl
    ipm goal apply by (enc_rep_loop block tag vecPtr bufPtr dq cap ab _ vsRest v0 slicePtr bs hslice_bd hfit)
    ipm frame
    ipm intro pure rv, [hsl', hcap']
    simp only [matchGprList]
    ipm ctx unfold [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
    ipm frame!

end LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
