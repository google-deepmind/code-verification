/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessQuerySer  -- proof-setup: allow-public-import NSerI, DesFOKN, PrimOKC, sLay, aEnc, adm, and layNoNatTag appear in public signatures

/-! # Point-width-polymorphic native layouts and `QueryGN` assembly (`Native/SessLayPt`) -/

public section

set_option autoImplicit false

open OracleSpec
open MainSecurity (BitCodec Fits RAMInstr RAMMacros RAMProgram packBits)
open ReductionDsl (AtomicSort Comp Iface Ops Ty atomicSig)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN queryPrimOKN)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesCost (layWB layW_of_le ndesTD ndesTD_mono ndes_desFOKN')
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode nwCode_length)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay LayOK LayOKList layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm aFrame aFrame_ok_nonPt sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag regQ_ge13 valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)

namespace Computational.Proofs.WordRAM.Native.SessLayPt

@[expose] def ptBitsOf (Pt : Type) [BitCodec Pt] [Zero Pt] : ℕ := (BitCodec.encode (0 : Pt)).length

theorem ptBitsOf_spec {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ptBitsOf Pt ≤ 512 ∧ ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt := by
  obtain ⟨k, hk512, hk⟩ := hPtFixed; have h0 : ptBitsOf Pt = k := hk 0
  exact ⟨h0 ▸ hk512, fun p => (hk p).trans h0.symm⟩

section LayoutPt
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

@[expose] def aFramePt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] : AtomicSort → Option Frame
  | .pbytes _ | .bytes _ => some (.listFixed 8)
  | .pu32 | .u32 => some (.fixed 32)
  | .u8 => some (.fixed 8)
  | .u64 => some (.fixed 64)
  | .bv128 => some (.fixed 128)
  | .bv256 | .pk | .idKey => some (.fixed 256)
  | .bv512 => some (.fixed 512)
  | .plain => some (.fixed (8 * ℓ))
  | .pt => some (.fixed (ptBitsOf Pt))
  | .fin _ | .ghostSt | .binSt => none

private theorem aFramePt_isSome (b : AtomicSort) : (aFramePt ℓ Pt b).isSome = (aFrame ℓ b).isSome := by cases b <;> rfl

private theorem aFramePt_eq_nonPt {b : AtomicSort} (hb : b ≠ .pt) : aFramePt ℓ Pt b = aFrame ℓ b := by
  cases b <;> first | rfl | exact (hb rfl).elim

private theorem aFramePt_ok (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (b : AtomicSort) (fr : Frame) (hfr : aFramePt ℓ Pt b = some fr) (v : (atomicSig ℓ Pt).den b) :
    fr.OK (aEnc ℓ Pt b v) := by
  by_cases hb : b = .pt
  · subst hb; cases hfr; exact hPt v
  · exact aFrame_ok_nonPt hb (aFramePt_eq_nonPt (Pt := Pt) hb ▸ hfr) v

@[expose] def sLayPt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] : (t : Ty (atomicSig ℓ Pt)) → t.NoTbl → Lay t
  | .base b, _ => .base b ((aFramePt ℓ Pt b).getD (.fixed 0))
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .opt t, h => .opt (sLayPt ℓ Pt t h)
  | .prod t u, h => .prod (sLayPt ℓ Pt t h.1) (sLayPt ℓ Pt u h.2)
  | .sum t u, h => .sum (sLayPt ℓ Pt t h.1) (sLayPt ℓ Pt u h.2)
  | .list t, h => .list (sLayPt ℓ Pt t h)
  | .tbl _, h => h.elim

theorem sLayPt_layEnc_eq_sLay : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => by simp only [sLayPt, sLay, layEnc]
  | .opt t, h, some a => by simp only [sLayPt, sLay, layEnc, sLayPt_layEnc_eq_sLay t h a]
  | .prod t u, h, v => by simp only [sLayPt, sLay, layEnc, sLayPt_layEnc_eq_sLay t h.1 v.1, sLayPt_layEnc_eq_sLay u h.2 v.2]
  | .sum t _, h, .inl a => by simp only [sLayPt, sLay, layEnc, sLayPt_layEnc_eq_sLay t h.1 a]
  | .sum _ u, h, .inr b => by simp only [sLayPt, sLay, layEnc, sLayPt_layEnc_eq_sLay u h.2 b]
  | .list t, h, l => by
      simp only [sLayPt, sLay, layEnc]
      induction l with
      | nil => simp only [layEncList]
      | cons a l ih => simp only [layEncList, sLayPt_layEnc_eq_sLay t h a, ih]
  | .tbl _, h, _ => h.elim

theorem sLayPt_layEnc (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v = (t.bitCodec h).encode v :=
  (sLayPt_layEnc_eq_sLay t h v).trans (sLay_layEnc t h v)

theorem sLayPt_layOK (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      ∀ v : t.denote, LayOK (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v
  | .base b, _, ha, v => by
      obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.1 ((aFramePt_isSome (ℓ := ℓ) (Pt := Pt) b).trans ha)
      simp only [sLayPt, LayOK, hfr, Option.getD_some]; exact aFramePt_ok hPt b fr hfr v
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .opt _, _, _, none => by simp only [sLayPt, LayOK]
  | .opt t, h, ha, some a => by simp only [sLayPt, LayOK]; exact sLayPt_layOK hPt t h ha a
  | .prod t u, h, ha, v => by
      simp only [sLayPt, LayOK]
      exact ⟨sLayPt_layOK hPt t h.1 (Bool.and_eq_true_iff.1 ha).1 v.1, sLayPt_layOK hPt u h.2 (Bool.and_eq_true_iff.1 ha).2 v.2⟩
  | .sum t _, h, ha, .inl a => by simp only [sLayPt, LayOK]; exact sLayPt_layOK hPt t h.1 (Bool.and_eq_true_iff.1 ha).1 a
  | .sum _ u, h, ha, .inr b => by simp only [sLayPt, LayOK]; exact sLayPt_layOK hPt u h.2 (Bool.and_eq_true_iff.1 ha).2 b
  | .list t, h, ha, l => by
      simp only [sLayPt, LayOK]
      induction l with
      | nil => simp only [LayOKList]
      | cons a l ih => simp only [LayOKList]; exact ⟨sLayPt_layOK hPt t h ha a, ih⟩
  | .tbl _, h, _, _ => h.elim

theorem sLayPt_layWB : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), layWB (sLayPt ℓ Pt t h) = 0
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h | .list t, h => sLayPt_layWB t h
  | .prod t u, h | .sum t u, h => by simp only [sLayPt, layWB, sLayPt_layWB t h.1, sLayPt_layWB u h.2]; rfl
  | .tbl _, h => h.elim

theorem sLayPt_layW (w : ℕ) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : LayW w (sLayPt ℓ Pt t h) :=
  layW_of_le _ (by rw [sLayPt_layWB]; exact Nat.zero_le w)

theorem layNoNatTag_sLayPt : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
    layNoNatTag (sLayPt ℓ Pt t h) = layNoNatTag (sLay ℓ Pt t h)
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h | .list t, h => layNoNatTag_sLayPt t h
  | .prod t u, h | .sum t u, h => congrArg₂ (· && ·) (layNoNatTag_sLayPt t h.1) (layNoNatTag_sLayPt u h.2)
  | .tbl _, h => h.elim

@[expose] def sLayPtDesCode (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    List (RAMInstr numRegs) :=
  nwCode (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)) regC regQ regX o

@[expose] def sLayPtDesLen (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : Nat :=
  8 + (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).len + 1

theorem sLayPtDesCode_length (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o).length = sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw t h :=
  nwCode_length _ _ _ _ _

theorem sLayPt_desFOKN_of_fits {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧ Fits w bs.length) :=
  ndes_desFOKN' _ (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ => ⟨hbs, sLayPt_layOK hPt t _ ha v, valFitsW_of_layNoNatTag _ hno v (hbs ▸ hf)⟩) hc

theorem nativeQueryPrimOKNPt {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap : Nat} {M : RAMMacros} (hw : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true) (g : I.Tag)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y) :
    PrimOKC (O := O) w M (aEnc ℓ Pt)
      (fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ cap)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w Lx + 12) :=
  queryPrimOKN (O := O) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl _ (hadm g))) v ∧ Fits w bs.length)
    hw g (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw (I.cod g) _)
    serKeepN_regFp_regQ rfl (fun p o hb hblk => nwSer_serFOK hw regQ_ge13 S0 M p o hb regX hblk)
    (fun _ _ x ⟨hws, hn⟩ => by rw [hbits x] at hws hn; exact ⟨hws, hn⟩) hdec
    (fun _ _ hblk => lenGuardOK (fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl _ (hadm g'))) y).length)
      (fun _ _ _ => Iff.rfl) (fun g' x y => by rw [hsplit g' x y, List.length_append]) hcap hblk
      (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw hPt (I.cod g) (hadm g) hno M p o hb hblk)
    (fun x y hy => ⟨_, ⟨rfl, fits_mono hcap hy⟩, hsplit g x y⟩)
    (fun x y hy => by rw [hsplit g x y, List.length_append]; exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
end LayoutPt

end Computational.Proofs.WordRAM.Native.SessLayPt
