/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseAlloc

/-!
# `libsignal-cli` `.rodata` Extraction, `Stores::open()` Packing, & SIMD Relocation (`Cli.MainExecMain1`)

Provides pure/spatial `.rodata` slice/16-byte constant extraction (`rodata_extract`,
`rodata_cst16`, `rodata_cst16_all`), empty `Stores::open()` packing (`pack_empty_stores_at_310`),
and 320-byte SIMD `StoresOwn` relocation lemmas (`storesOwn_to_simdBytes`, `storesOwn_of_simdBytes`)
shared by V5 `Cli.MainExecMain4` and `Cli.MainExecParseKeygen`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain1

open Arm64 ProofLib
open AtomSep (
  SepProp SepPersistent Entails RODataAtomLoaded
  ptsTo ptsTo_append ptsToUninit
  pers_dup pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
  roDataAtomLoaded_extract_slice
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainDataCtx CliMainDataCtxPart1 CliMainCoreLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  DirHeapOwn dirHdrBytes dirOwn_to_hdrBytes dirOwn_of_hdrBytes empty_storesOwn_of_hdrs
)
open LibsignalBinary.Generated.Cli (
  cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom
  cst16_off80Atom cst16_off90Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
)

/-! ## 1. `.rodata` Slice & 16-Byte Constant Extraction -/

theorem ctx_dup {ctx Q1 Q2 : SepProp} [SepPersistent ctx] (h1 : ctx ⊢ Q1) (h2 : ctx ⊢ Q2) :
    ctx ⊢ Q1 ∗ Q2 := by
  conv_lhs => rw [pers_dup ctx]
  exact sepConj_mono h1 h2

theorem ctx_pure_and {ctx : SepProp} [SepPersistent ctx] {P Q : Prop}
    (h1 : ctx ⊢ ⌜P⌝) (h2 : ctx ⊢ ⌜Q⌝) : ctx ⊢ ⌜P ∧ Q⌝ :=
  Entails.trans (ctx_dup h1 h2)
    (pure_sepConj_elim_left fun hp => AtomSep.pure_elim fun hq => AtomSep.pure_intro ⟨hp, hq⟩)

theorem rodata_extract {pl : LinkPlacement} {ctx : SepProp} (atom : ObjDataAtom)
    (bs : List (BitVec 8)) (hctx : ctx ⊢ RODataAtomLoaded atom pl)
    (hsub : 0 + bs.length ≤ atom.size := by decide) (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (htake : atom.bytes.take bs.length = bs := by decide) :
    (ctx ⊢ ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded bs) := by
  constructor
  · refine Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom pl) ?_)
    rw [← AtomSep.sepConj_emp (P := ⌜_⌝),
      ← AtomSep.sepConj_emp (P := ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝)]
    exact pure_sepConj_elim_left fun ⟨_, hb⟩ => pure_sepConj_intro_left (by omega) Entails.rfl
  · have hsl := Entails.trans hctx (roDataAtomLoaded_extract_slice (off := 0) (len := bs.length) hsub hnorel hlen)
    dsimp only [List.drop] at hsl; rw [BitVec.add_zero, htake] at hsl; exact hsl

theorem rodata_cst16 {pl : LinkPlacement} {ctx : SepProp} (atom : ObjDataAtom)
    (hctx : ctx ⊢ RODataAtomLoaded atom pl)
    (hal16 : Nat.max atom.align 1 = 16 := by decide) (hsz16 : atom.size = 16 := by decide)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    (ctx ⊢ ⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧ (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) := by
  refine ⟨Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom pl) ?_),
    Entails.trans hctx (roDataAtomLoaded_noRelocs hnorel hlen)⟩
  rw [hal16, hsz16]; exact AtomSep.pure_elim fun ⟨ha, hb⟩ => AtomSep.pure_intro ⟨ha, by omega⟩

abbrev Cst16Pure (pl : LinkPlacement) : Prop :=
  ((pl.atomAddr cst16_off40Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off40Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off50Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off50Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off60Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off60Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off70Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off70Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off80Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off80Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off90Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off90Atom.id).toNat + 16 ≤ 2 ^ 64)

abbrev Cst16Ro (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off40Atom.id) .discarded cst16_off40Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded cst16_off50Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded cst16_off60Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded cst16_off70Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded cst16_off80Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded cst16_off90Atom.bytes

theorem rodata_cst16_all {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrm : ctx ⊢ CliMainCoreLoadedCtx pl) :
    (ctx ⊢ ⌜Cst16Pure pl⌝) ∧ (ctx ⊢ Cst16Ro pl) := by
  have hmd1 : ctx ⊢ CliMainDataCtxPart1 pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)
  have hc40 := rodata_cst16 cst16_off40Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc50 := rodata_cst16 cst16_off50Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc60 := rodata_cst16 cst16_off60Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc70 := rodata_cst16 cst16_off70Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc80 := rodata_cst16 cst16_off80Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc90 := rodata_cst16 cst16_off90Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  exact ⟨ctx_pure_and hc40.1 (ctx_pure_and hc50.1 (ctx_pure_and hc60.1 (ctx_pure_and hc70.1 (ctx_pure_and hc80.1 hc90.1)))),
    ctx_dup hc40.2 (ctx_dup hc50.2 (ctx_dup hc60.2 (ctx_dup hc70.2 (ctx_dup hc80.2 hc90.2))))⟩

/-! ## 2. `Stores::open()` Empty Packing (`spF + 0x310`) -/

private theorem join_dirHdr40 (p pp : BitVec 64) (plen : Nat) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 8#64) ∗
      ptsTo (p + 16#64) .full (leBytes64 0#64) ∗ ptsTo (p + 24#64) .full (leBytes64 pp) ∗
      ptsTo (p + 32#64) .full (leBytes64 (BitVec.ofNat 64 plen))) =
    ptsTo p .full (dirHdrBytes 0 8#64 0 pp plen) := by
  dsimp only [dirHdrBytes]
  rw [ptsTo_append (by change 32 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 24 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 16 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64).length = 16#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64).length = 24#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64 ++ leBytes64 pp).length = 32#64 from rfl]
  simp only [AtomSep.sepConj_assoc]

private theorem split_simd_cst16 (q : BitVec 64) (bs : List (BitVec 8)) (plen : Nat)
    (heq : leBytes128 (word128OfBytesLE bs 0) = leBytes64 (BitVec.ofNat 64 plen) ++ leBytes64 0#64 := by decide) :
    ptsTo q .full (leBytes128 (word128OfBytesLE bs 0)) =
      (ptsTo q .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ ptsTo (q + 8#64) .full (leBytes64 0#64)) := by
  rw [heq, ← ptsToU64_pair_eq]; rfl

theorem pack_empty_stores_at_310 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {spF : BitVec 64} (hst320 : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64) :
    (ptsTo (spF + 0x310#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x318#64) .full (leBytes64 8#64) ∗
      ptsTo (spF + 0x320#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x328#64) .full (leBytes64 1#64) ∗
      ptsTo (spF + 0x330#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x338#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x340#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x348#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x350#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id)) ∗
      ptsTo (spF + 0x358#64) .full (leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0)) ∗
      ptsTo (spF + 0x368#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x370#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x378#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)) ∗
      ptsTo (spF + 0x380#64) .full (leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0)) ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x398#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x3a0#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)) ∗
      ptsTo (spF + 0x3a8#64) .full (leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0)) ∗
      ptsTo (spF + 0x3b8#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3c0#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x3c8#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)) ∗
      ptsTo (spF + 0x3d0#64) .full (leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0)) ∗
      ptsTo (spF + 0x3e0#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x3f0#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id)) ∗
      ptsTo (spF + 0x3f8#64) .full (leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0)) ∗
      ptsTo (spF + 0x408#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x410#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x418#64) .full (leBytes64 (pl.atomAddr cst8Atom.id)) ∗
      ptsTo (spF + 0x420#64) .full (leBytes128 (word128OfBytesLE cst16_off90Atom.bytes 0)) ∗
      ptsTo (spF + 0x430#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x438#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x440#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)) ∗
      ptsTo (spF + 0x448#64) .full (leBytes64 6#64)) ⊢ StoresOwn pl block (spF + 0x310#64) .full {} := by
  have hd : ∀ (off p8 p16 p24 p32 pp : BitVec 64) (plen : Nat) (R : SepProp),
      (spF + off) + 8#64 = spF + p8 → (spF + off) + 16#64 = spF + p16 →
      (spF + off) + 24#64 = spF + p24 → (spF + off) + 32#64 = spF + p32 →
      (ptsTo (spF + off) .full (leBytes64 0#64) ∗ ptsTo (spF + p8) .full (leBytes64 8#64) ∗
        ptsTo (spF + p16) .full (leBytes64 0#64) ∗ ptsTo (spF + p24) .full (leBytes64 pp) ∗
        ptsTo (spF + p32) .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ R) =
      (ptsTo (spF + off) .full (dirHdrBytes 0 8#64 0 pp plen) ∗ R) := fun _ _ _ _ _ _ _ _ h8 h16 h24 h32 => by
    rw [← h8, ← h16, ← h24, ← h32, ← join_dirHdr40]; simp only [AtomSep.sepConj_assoc]
  rw [split_simd_cst16 (spF + 0x358#64) cst16_off40Atom.bytes 10,
      split_simd_cst16 (spF + 0x380#64) cst16_off50Atom.bytes 15,
      split_simd_cst16 (spF + 0x3a8#64) cst16_off60Atom.bytes 23,
      split_simd_cst16 (spF + 0x3d0#64) cst16_off70Atom.bytes 26,
      split_simd_cst16 (spF + 0x3f8#64) cst16_off80Atom.bytes 17,
      split_simd_cst16 (spF + 0x420#64) cst16_off90Atom.bytes 8,
      show (spF + 0x358#64) + 8#64 = spF + 0x360#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x380#64) + 8#64 = spF + 0x388#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x3a8#64) + 8#64 = spF + 0x3b0#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x3f8#64) + 8#64 = spF + 0x400#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x420#64) + 8#64 = spF + 0x428#64 by rw [BitVec.add_assoc]; rfl]
  simp only [AtomSep.sepConj_assoc]
  rw [hd 0x310#64 0x318#64 0x320#64 0x328#64 0x330#64 _ 0 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x338#64 0x340#64 0x348#64 0x350#64 0x358#64 _ 10 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x360#64 0x368#64 0x370#64 0x378#64 0x380#64 _ 15 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x388#64 0x390#64 0x398#64 0x3a0#64 0x3a8#64 _ 23 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x3b0#64 0x3b8#64 0x3c0#64 0x3c8#64 0x3d0#64 _ 26 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x3d8#64 0x3e0#64 0x3e8#64 0x3f0#64 0x3f8#64 _ 17 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x400#64 0x408#64 0x410#64 0x418#64 0x420#64 _ 8 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      show spF + 0x430#64 = (spF + 0x428#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x438#64 = (spF + 0x428#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x440#64 = (spF + 0x428#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x448#64 = (spF + 0x428#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
      join_dirHdr40 (spF + 0x428#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6,
      show spF + 0x338#64 = (spF + 0x310#64) + 40#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x360#64 = (spF + 0x310#64) + 80#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x388#64 = (spF + 0x310#64) + 120#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x3b0#64 = (spF + 0x310#64) + 160#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x3d8#64 = (spF + 0x310#64) + 200#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x400#64 = (spF + 0x310#64) + 240#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x428#64 = (spF + 0x310#64) + 280#64 by rw [BitVec.add_assoc]; rfl]
  exact empty_storesOwn_of_hdrs pl block hst320

/-! ## 3. 320-Byte SIMD `StoresOwn` Relocation Helpers -/

@[expose] def dirSimdBytes (q0 q1 : BitVec 128) (w4 : BitVec 64) : List (BitVec 8) :=
  leBytes128 q0 ++ leBytes128 q1 ++ leBytes64 w4

@[simp] theorem dirSimdBytes_length (q0 q1 : BitVec 128) (w4 : BitVec 64) :
    (dirSimdBytes q0 q1 w4).length = 40 := rfl

theorem dirHdrBytes_eq_simd (cap : Nat) (bufPtr : BitVec 64) (len : Nat)
    (pathPtr : BitVec 64) (pathLen : Nat) :
    dirHdrBytes cap bufPtr len pathPtr pathLen =
      dirSimdBytes (bufPtr ++ BitVec.ofNat 64 cap) (pathPtr ++ BitVec.ofNat 64 len) (BitVec.ofNat 64 pathLen) := by
  unfold dirHdrBytes dirSimdBytes
  rw [AtomSep.Pure.leBytes128_append, AtomSep.Pure.leBytes128_append]
  simp only [List.append_assoc]

@[expose] def storesSimdBytes (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : List (BitVec 8) :=
  dirSimdBytes a0 b0 c0 ++ dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++
  dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7

@[simp] theorem storesSimdBytes_length (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).length = 320 := by
  simp [storesSimdBytes]

def StoresRelocInv (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (st : StoresState)
    (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : SepProp :=
  ∃ₛ (c1' c2' c3' c4' c5' c6' c7' : Nat) (p1 p2 p3 p4 p5 p6 p7 : BitVec 64),
    ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0 ∧ b0 = (1#64 : BitVec 64) ++ BitVec.ofNat 64 st.identityOwn.length ∧ c0 = 0#64 ∧
      a1 = p1 ++ BitVec.ofNat 64 c1' ∧ b1 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id ++ BitVec.ofNat 64 st.identityPeers.length ∧ c1 = 10#64 ∧
      a2 = p2 ++ BitVec.ofNat 64 c2' ∧ b2 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id ++ BitVec.ofNat 64 st.signed.length ∧ c2 = 15#64 ∧
      a3 = p3 ++ BitVec.ofNat 64 c3' ∧ b3 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id ++ BitVec.ofNat 64 st.kyberOneTime.length ∧ c3 = 23#64 ∧
      a4 = p4 ++ BitVec.ofNat 64 c4' ∧ b4 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id ++ BitVec.ofNat 64 st.kyberLastResort.length ∧ c4 = 26#64 ∧
      a5 = p5 ++ BitVec.ofNat 64 c5' ∧ b5 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id ++ BitVec.ofNat 64 st.oneTime.length ∧ c5 = 17#64 ∧
      a6 = p6 ++ BitVec.ofNat 64 c6' ∧ b6 = pl.atomAddr cst8Atom.id ++ BitVec.ofNat 64 st.sessions.length ∧ c6 = 8#64 ∧
      a7 = p7 ++ BitVec.ofNat 64 c7' ∧ b7 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id ++ BitVec.ofNat 64 st.pubDir.length ∧ c7 = 6#64⌝ ∗
    DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗
    DirHeapOwn block c2' p2 st.signed ∗ DirHeapOwn block c3' p3 st.kyberOneTime ∗
    DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
    DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir

private theorem join_8x40_ptsTo (ptr : BitVec 64) {s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 8)}
    (h0 : s0.length = 40) (h1 : s1.length = 40) (h2 : s2.length = 40) (h3 : s3.length = 40)
    (h4 : s4.length = 40) (h5 : s5.length = 40) (h6 : s6.length = 40) (h7 : s7.length = 40) :
    (ptsTo ptr .full s0 ∗ ptsTo (ptr + 40#64) .full s1 ∗ ptsTo (ptr + 80#64) .full s2 ∗ ptsTo (ptr + 120#64) .full s3 ∗
      ptsTo (ptr + 160#64) .full s4 ∗ ptsTo (ptr + 200#64) .full s5 ∗ ptsTo (ptr + 240#64) .full s6 ∗ ptsTo (ptr + 280#64) .full s7) =
    ptsTo ptr .full (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  have l0 : BitVec.ofNat 64 s0.length = 40#64 := by rw [h0]
  have l1 : BitVec.ofNat 64 (s0 ++ s1).length = 80#64 := by simp [h0, h1]
  have l2 : BitVec.ofNat 64 (s0 ++ s1 ++ s2).length = 120#64 := by simp [h0, h1, h2]
  have l3 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3).length = 160#64 := by simp [h0, h1, h2, h3]
  have l4 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 200#64 := by simp [h0, h1, h2, h3, h4]
  have l5 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 240#64 := by simp [h0, h1, h2, h3, h4, h5]
  have l6 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = 280#64 := by simp [h0, h1, h2, h3, h4, h5, h6]
  rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6, h7]), ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5]), ptsTo_append (by simp [h0, h1, h2, h3, h4]),
      ptsTo_append (by simp [h0, h1, h2, h3]), ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h0, h1]),
      l0, l1, l2, l3, l4, l5, l6]
  simp only [AtomSep.sepConj_assoc]

private theorem exI {α : Type} {L : SepProp} {P : α → SepProp} {x : α} (h : L ⊢ P x) :
    L ⊢ ∃ₛ y, P y := Entails.trans h (sepExists_intro P x)

theorem storesOwn_to_simdBytes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : StoresState) :
    StoresOwn pl block ptr .full st ⊢
      ∃ₛ (cap0 : Nat) (buf0 : BitVec 64) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
         (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64),
        ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0⌝ ∗
        ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
        StoresRelocInv pl block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold StoresOwn; apply pure_sepConj_elim_left; intro _hp320
  refine Entails.trans (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
      (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
        (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (dirOwn_to_hdrBytes block _ _ _ _)))))))) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro c7'; apply sepExists_elim; intro p7; apply sepExists_elim; intro c6'; apply sepExists_elim; intro p6
  apply sepExists_elim; intro c5'; apply sepExists_elim; intro p5; apply sepExists_elim; intro c4'; apply sepExists_elim; intro p4
  apply sepExists_elim; intro c3'; apply sepExists_elim; intro p3; apply sepExists_elim; intro c2'; apply sepExists_elim; intro p2
  apply sepExists_elim; intro c1'; apply sepExists_elim; intro p1; apply sepExists_elim; intro cap0; apply sepExists_elim; intro buf0
  have hc0_pure : DirHeapOwn block cap0 buf0 st.identityOwn ⊢ ⌜cap0 < 2 ^ 63⌝ ∗ DirHeapOwn block cap0 buf0 st.identityOwn := by
    unfold DirHeapOwn; apply pure_sepConj_elim_left; intro hp; exact pure_sepConj_intro_left hp.2.1 (pure_sepConj_intro_left hp Entails.rfl)
  refine Entails.trans (Q := DirHeapOwn block cap0 buf0 st.identityOwn ∗ ((ptsTo ptr .full (dirHdrBytes cap0 buf0 st.identityOwn.length 1#64 0) ∗
      ptsTo (ptr + 40#64) .full (dirHdrBytes c1' p1 st.identityPeers.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10) ∗
      ptsTo (ptr + 80#64) .full (dirHdrBytes c2' p2 st.signed.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15) ∗
      ptsTo (ptr + 120#64) .full (dirHdrBytes c3' p3 st.kyberOneTime.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23) ∗
      ptsTo (ptr + 160#64) .full (dirHdrBytes c4' p4 st.kyberLastResort.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26) ∗
      ptsTo (ptr + 200#64) .full (dirHdrBytes c5' p5 st.oneTime.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17) ∗
      ptsTo (ptr + 240#64) .full (dirHdrBytes c6' p6 st.sessions.length (pl.atomAddr cst8Atom.id) 8) ∗
      ptsTo (ptr + 280#64) .full (dirHdrBytes c7' p7 st.pubDir.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6)) ∗
     (DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir)))
    (by sep_cancel) (Entails.trans (sepConj_mono_left _ hc0_pure) ?_)
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap0
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ ptsTo (ptr + 40#64) .full _ ∗ ptsTo (ptr + 80#64) .full _ ∗ ptsTo (ptr + 120#64) .full _ ∗
      ptsTo (ptr + 160#64) .full _ ∗ ptsTo (ptr + 200#64) .full _ ∗ ptsTo (ptr + 240#64) .full _ ∗ ptsTo (ptr + 280#64) .full _) ∗
     (DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir)) (by sep_cancel) ?_
  simp only [dirHdrBytes_eq_simd]; rw [join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]
  apply exI (x := cap0); apply exI (x := buf0); iterate 24 apply exI
  refine pure_sepConj_intro_left ⟨hcap0, rfl⟩ ?_; unfold storesSimdBytes StoresRelocInv; refine sepConj_mono_right _ ?_
  apply exI (x := c1'); apply exI (x := c2'); apply exI (x := c3'); apply exI (x := c4'); apply exI (x := c5'); apply exI (x := c6'); apply exI (x := c7')
  apply exI (x := p1); apply exI (x := p2); apply exI (x := p3); apply exI (x := p4); apply exI (x := p5); apply exI (x := p6); apply exI (x := p7)
  exact pure_sepConj_intro_left ⟨hcap0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl

theorem storesOwn_of_simdBytes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} (hp320 : ptr.toNat + 320 ≤ 2 ^ 64) (st : StoresState) (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128) (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
      StoresRelocInv pl block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ⊢
      StoresOwn pl block ptr .full st := by
  unfold StoresRelocInv storesSimdBytes; simp only [AtomSep.sepExists_sepConj_right]
  iterate 14 (apply sepExists_elim; intro)
  rename_i c1' c2' c3' c4' c5' c6' c7' p1 p2 p3 p4 p5 p6 p7
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]
  simp only [← dirHdrBytes_eq_simd]
  unfold StoresOwn; refine pure_sepConj_intro_left hp320 ?_
  have hb : ∀ (off : Nat), off + 40 ≤ 320 → (ptr + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := fun off ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine Entails.trans ?_
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := cap0) (bufPtr := buf0) (by omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := c1') (bufPtr := p1) (hb 40 (by omega)))
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := c2') (bufPtr := p2) (hb 80 (by omega)))
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := c3') (bufPtr := p3) (hb 120 (by omega)))
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := c4') (bufPtr := p4) (hb 160 (by omega)))
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := c5') (bufPtr := p5) (hb 200 (by omega)))
    (sepConj_mono (dirOwn_of_hdrBytes block (cap := c6') (bufPtr := p6) (hb 240 (by omega)))
      (dirOwn_of_hdrBytes block (cap := c7') (bufPtr := p7) (hb 280 (by omega))))))))))
  sep_perm

end LibsignalBinary.Proofs.Cli.MainExecMain1
