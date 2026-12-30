/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.TicketLock
public import ProofLib.Arm64.Concurrent.Lib.FutexSync
public import AsmCore.Process.Elf64
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWorldBridge
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# End-to-End Multi-Threaded Client Adequacy Proofs (`ProofLib.Arm64.Concurrent.Lib.Examples`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Demonstrates the full concurrency library end-to-end on a concrete 2-thread AArch64
  shared-counter increment program executing under `Program.pureMem`:
  1. `main` (`0x1000`) spawns a worker thread via `SYS_clone` (`CLONE_THREAD_REQUIRED = 0x10f00`).
     If the kernel returns `-EAGAIN` or `-ENOMEM`, `main` branches to `fail` (`0x1200`) and calls
     `SYS_exit_group(11)`.
  2. Otherwise, `main` and `worker` (`0x1100`) each concurrently acquire an arbitrary `IsLock`
     at `0x2000`, perform a non-atomic `LDR`/`ADD`/`STR` increment of the shared 32-bit counter at
     `0x2008` (updating their `ghostHalf` contribution from `0` to `1`), and release the lock.
  3. `worker` signals a blocking one-shot `FutexLatch` at `0x200c` (transferring its `ghostHalf`
     witness `1` via `STLR` + `FUTEX_WAKE_PRIVATE`) and exits via `SYS_exit(0)`.
  4. `main` joins via `FutexLatch` `wait` (`LDAR` + `FUTEX_WAIT_PRIVATE`), re-acquires the lock,
     reads the counter into callee-saved `W19`, releases the lock (exercising
     `PreservesCalleeRegs`), and calls `SYS_exit_group(X19)`.
- **Closed adequacy theorems** (all four locks instantiated on the same `counter_program_wp` and
  closed through `MtAdequacyUnified.mt_wpGen_adequacy_outcome_erased_excl` and
  `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`, `0 sorry`, standard axioms):
  - `counter_lseSpinLock_adequacy`, `counter_lseSpinLock_partialRunsTo`
  - `counter_ticketLock_adequacy`, `counter_ticketLock_partialRunsTo`
  - `counter_futexMutex_adequacy`, `counter_futexMutex_partialRunsTo`
  - `counter_llscSpinLock_adequacy`, `counter_llscSpinLock_partialRunsTo` (for an arbitrary finite
    LL/SC spurious-failure oracle `exclFails : List Bool`)
  - `lock_nonTimeless_payload_acquire` (sanity check instantiating `IsLock` on `▷ Q` without
    `Timeless Q`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs MachineFrag MachineRelProp UserVaMapped
  fragRegs fragTpidr fragCodeAt fragPtsTo fragCodeAtCore fragPtsToCore
  fragSigAltStack fragSigMask fragSigPending fragStdout fragStderr fragFsEntries
  CodeCellUR)
open Iris Iris.BI

/-! ## 0. Private BI & Stepping Combinators -/

private theorem mtIProp_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := mtIProp_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := mtIProp_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {R Q : MtIPropFor Extra} (h : φ → R ⊢ Q) : iprop(⌜φ⌝ ∗ R) ⊢ Q :=
  (sep_mono (pure_elim' fun hφ => wand_intro (sep_elim_right.trans (h hφ))) .rfl).trans wand_elim_left

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ x, iprop(Φ x ∗ R) ⊢ Q) : iprop((∃ x, Φ x) ∗ R) ⊢ Q :=
  sep_exists_right.mp.trans (exists_elim h)

private theorem or_elim_sep_l {Extra : Nat → Iris.GFunctor}
    {P1 P2 R Q : MtIPropFor Extra}
    (h1 : iprop(P1 ∗ R) ⊢ Q) (h2 : iprop(P2 ∗ R) ⊢ Q) :
    iprop((P1 ∨ P2) ∗ R) ⊢ Q :=
  (sep_mono (or_elim (wand_intro h1) (wand_intro h2)) .rfl).trans wand_elim_left

private theorem pers_dup {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) [Persistent P] :
    P ⊢ iprop(P ∗ P) :=
  persistent_sep_dup_mp

private theorem fupd_exists_step {Extra : Nat → Iris.GFunctor} {α : Type}
    {E : CoPset} {P A R Q : MtIPropFor Extra} {B : α → MtIPropFor Extra}
    (h : A ⊢ |={E, E}=> iprop(∃ x : α, B x))
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : ∀ x : α, iprop(B x ∗ R) ⊢ |={E, E}=> Q) :
    P ⊢ |={E, E}=> Q :=
  fupd_step h hsplit (exists_elim_sep_l hcont)

private theorem codeWords_erased_dup_lookup {Extra : Nat → Iris.GFunctor}
    {base pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i)) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace) ⊢
      iprop((codeWord pc w ∗ erasedTrace) ∗ (codeWords base ws ∗ erasedTrace)) := by
  refine (pers_dup _).trans ?_
  exact sep_mono (sep_mono (codeWords_lookup i hget haddr) .rfl) .rfl

private theorem wpStop_pure_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs}
    {F : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ F) ⊢
      wpStop prog stop tid E pc') :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (Extra := Extra)
    (wpOneStep_evalPureWord halign heval)
    (R := iprop(codeWords base ws ∗ erasedTrace ∗ F)) ?_ ?_
  · refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F) =
      iprop((codeWords base ws ∗ erasedTrace) ∗ regsOwnAt tid rb ∗ F))).trans ?_
    refine (sep_mono (codeWords_erased_dup_lookup i hget haddr) .rfl).trans ?_
    exact entails_of_eq (by ac_rfl)
  · exact sep_elim_right.trans ((entails_of_eq (by ac_rfl)).trans hcont)

private theorem wpStop_ldr32_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc ea off : BitVec 64}
    {ws : List (BitVec 32)} {w v : BitVec 32} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs} {F : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗
                   regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ F) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (Extra := Extra)
    (wpOneStep_ldr32 (ea := ea) (v := v) (dq := dq) halign hdec hrn hea)
    (R := iprop(codeWords base ws ∗ erasedTrace ∗ F)) ?_ ?_
  · refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ F) =
      iprop((codeWords base ws ∗ erasedTrace) ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ F))).trans ?_
    refine (sep_mono (codeWords_erased_dup_lookup i hget haddr) .rfl).trans ?_
    exact entails_of_eq (by ac_rfl)
  · exact sep_elim_right.trans ((entails_of_eq (by ac_rfl)).trans hcont)

private theorem wpStop_str32_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc ea off : BitVec 64}
    {ws : List (BitVec 32)} {w old : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
                   ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ F) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (Extra := Extra)
    (wpOneStep_str32 (ea := ea) (old := old) (r := r) halign hdec hrn hea)
    (R := iprop(codeWords base ws ∗ erasedTrace ∗ F)) ?_ ?_
  · refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ F) =
      iprop((codeWords base ws ∗ erasedTrace) ∗ regsOwnAt tid rb ∗
            ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ F))).trans ?_
    refine (sep_mono (codeWords_erased_dup_lookup i hget haddr) .rfl).trans ?_
    exact entails_of_eq (by ac_rfl)
  · exact sep_elim_right.trans ((entails_of_eq (by ac_rfl)).trans hcont)

/-! ## 1. Concrete Memory Layout & AArch64 Machine Code -/

@[expose] def counterMainAddr   : BitVec 64 := 0x1000#64
@[expose] def counterWorkerAddr : BitVec 64 := 0x1100#64
@[expose] def counterFailAddr   : BitVec 64 := 0x1200#64
@[expose] def counterAcqAddr    : BitVec 64 := 0x1400#64
@[expose] def counterRelAddr    : BitVec 64 := 0x1500#64
@[expose] def counterSigAddr    : BitVec 64 := 0x1600#64
@[expose] def counterWaitAddr   : BitVec 64 := 0x1700#64

@[expose] def counterLockAddr   : BitVec 64 := 0x2000#64
@[expose] def counterCellAddr   : BitVec 64 := 0x2008#64
@[expose] def counterDoneAddr   : BitVec 64 := 0x200c#64

/-- `main` thread code at `0x1000` (26 instructions, 104 bytes). -/
@[expose] def counterMainWords : List (BitVec 32) :=
  [ 0xd281e000#32   -- 0  (0x1000): movz x0, #0x0f00
  , 0xf2a00020#32   -- 1  (0x1004): movk x0, #0x1, lsl #16   (CLONE_THREAD_REQUIRED = 0x10f00)
  , 0xd2800001#32   -- 2  (0x1008): movz x1, #0
  , 0xd2801b88#32   -- 3  (0x100c): movz x8, #220            (SYS_CLONE)
  , 0xd4000001#32   -- 4  (0x1010): svc  #0
  , 0xb4000760#32   -- 5  (0x1014): cbz  x0, #0xec           (-> 0x1100 worker)
  , 0xb7f80f40#32   -- 6  (0x1018): tbnz x0, #63, #0x1e8     (-> 0x1200 fail)
  , 0xd2840000#32   -- 7  (0x101c): movz x0, #0x2000
  , 0x940000f8#32   -- 8  (0x1020): bl   #0x3e0              (-> 0x1400 acquire)
  , 0xd2840100#32   -- 9  (0x1024): movz x0, #0x2008
  , 0xb9400001#32   -- 10 (0x1028): ldr  w1, [x0]
  , 0x11000421#32   -- 11 (0x102c): add  w1, w1, #1
  , 0xb9000001#32   -- 12 (0x1030): str  w1, [x0]
  , 0xd2840000#32   -- 13 (0x1034): movz x0, #0x2000
  , 0x94000132#32   -- 14 (0x1038): bl   #0x4c8              (-> 0x1500 release)
  , 0xd2840180#32   -- 15 (0x103c): movz x0, #0x200c
  , 0x940001b0#32   -- 16 (0x1040): bl   #0x6c0              (-> 0x1700 latch_wait)
  , 0xd2840000#32   -- 17 (0x1044): movz x0, #0x2000
  , 0x940000ee#32   -- 18 (0x1048): bl   #0x3b8              (-> 0x1400 acquire)
  , 0xd2840100#32   -- 19 (0x104c): movz x0, #0x2008
  , 0xb9400013#32   -- 20 (0x1050): ldr  w19, [x0]
  , 0xd2840000#32   -- 21 (0x1054): movz x0, #0x2000
  , 0x9400012a#32   -- 22 (0x1058): bl   #0x4a8              (-> 0x1500 release)
  , 0x91000260#32   -- 23 (0x105c): add  x0, x19, #0
  , 0xd2800bc8#32   -- 24 (0x1060): movz x8, #94             (SYS_EXIT_GROUP)
  , 0xd4000001#32 ] -- 25 (0x1064): svc  #0

/-- `worker` thread code at `0x1100` (13 instructions, 52 bytes). -/
@[expose] def counterWorkerWords : List (BitVec 32) :=
  [ 0xd2840000#32   -- 0  (0x1100): movz x0, #0x2000
  , 0x940000bf#32   -- 1  (0x1104): bl   #0x2fc              (-> 0x1400 acquire)
  , 0xd2840100#32   -- 2  (0x1108): movz x0, #0x2008
  , 0xb9400001#32   -- 3  (0x110c): ldr  w1, [x0]
  , 0x11000421#32   -- 4  (0x1110): add  w1, w1, #1
  , 0xb9000001#32   -- 5  (0x1114): str  w1, [x0]
  , 0xd2840000#32   -- 6  (0x1118): movz x0, #0x2000
  , 0x940000f9#32   -- 7  (0x111c): bl   #0x3e4              (-> 0x1500 release)
  , 0xd2840180#32   -- 8  (0x1120): movz x0, #0x200c
  , 0x94000137#32   -- 9  (0x1124): bl   #0x4dc              (-> 0x1600 latch_signal)
  , 0xd2800000#32   -- 10 (0x1128): movz x0, #0
  , 0xd2800ba8#32   -- 11 (0x112c): movz x8, #93             (SYS_EXIT)
  , 0xd4000001#32 ] -- 12 (0x1130): svc  #0

/-- Clone-failure exit stub at `0x1200` (3 instructions, 12 bytes). -/
@[expose] def counterFailWords : List (BitVec 32) :=
  [ 0xd2800160#32   -- 0 (0x1200): movz x0, #11              (EAGAIN)
  , 0xd2800bc8#32   -- 1 (0x1204): movz x8, #94              (SYS_EXIT_GROUP)
  , 0xd4000001#32 ] -- 2 (0x1208): svc  #0

/-! ## 2. Concrete Initial `Arm64.State` & `MtMachineRelProp` Witness -/

/-- Sorted list of executable code segments for a given lock's `(acqWords, relWords)`. -/
@[expose] def counterCodeSegs (acqWords relWords : List (BitVec 32)) :
    List (BitVec 64 × List (BitVec 8)) :=
  [ (counterMainAddr,   wordsToBytes counterMainWords)
  , (counterWorkerAddr, wordsToBytes counterWorkerWords)
  , (counterFailAddr,   wordsToBytes counterFailWords)
  , (counterAcqAddr,    wordsToBytes acqWords)
  , (counterRelAddr,    wordsToBytes relWords)
  , (counterSigAddr,    wordsToBytes futexLatchSignalWords)
  , (counterWaitAddr,   wordsToBytes futexLatchWaitWords) ]

/-- Look up byte `a` in a list of `(base, bytes)` segments. -/
@[expose] def lookupCodeSeg : List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
    if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
    else lookupCodeSeg rest a

/-- Initial memory permissions: `[0x1000, 0x1800)` is `RX`, `[0x2000, 0x2010)` is `RW`. -/
@[expose] def counterInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800 then some Perm.rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010 then some Perm.rw
  else none

/-- Initial memory bytes: loaded code segments in `[0x1000, 0x1800)`, zero everywhere else. -/
@[expose] def counterInitBytes (acqWords relWords : List (BitVec 32)) (a : BitVec 64) : BitVec 8 :=
  (lookupCodeSeg (counterCodeSegs acqWords relWords) a).getD 0#8

/-- Initial standard file descriptors (`0` = stdin, `1` = stdout, `2` = stderr). -/
@[expose] def counterInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then
    some { accMode := .rdonly, append := false, cloexec := false,
           offset := 0, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then
    some { accMode := .wronly, append := false, cloexec := false,
           offset := 0, kind := .stdio }
  else none

/-- Concrete initial single-thread `Arm64.State` for the 2-thread shared-counter program,
    parameterized by the lock's `acquire`/`release` words and an arbitrary finite LL/SC
    spurious-failure oracle stream `exclFails`. -/
@[expose] def counterInitState (acqWords relWords : List (BitVec 32))
    (exclFails : List Bool := []) : Arm64.State where
  regs      := RegFile.empty
  vregs     := VRegFile.empty
  sp        := 0x4000#64
  pc        := counterMainAddr
  pstate    := PState.zero
  mem       := Mem.ofFn (counterInitBytes acqWords relWords) counterInitPerm
  tpidrEl0  := 0#64
  fpsr      := 0#32
  dit       := false
  exclFails := exclFails
  cpu       := CpuProfile.armv8_1
  sve       := SveState.empty
  status    := .Running
  os        := { fs := AsmCore.Process.initFsState {} }

private def codeFragOfSegs : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (base, bs) :: rest => fragCodeAt base bs • codeFragOfSegs rest

private def SegsSortedIn (lo hi : Nat) : List (BitVec 64 × List (BitVec 8)) → Prop
  | [] => True
  | (base, bs) :: rest =>
    lo ≤ base.toNat ∧ base.toNat + bs.length ≤ hi ∧
    SegsSortedIn (base.toNat + bs.length) hi rest

private theorem sub_toNat_lt_iff {a base : BitVec 64} {len : Nat}
    (hno : base.toNat + len ≤ 2 ^ 64) :
    (a - base).toNat < len ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  have ha := a.isLt; have hb := base.isLt
  rw [BitVec.toNat_sub]
  omega

private theorem lookupCodeSeg_none_of_lt {segs : List (BitVec 64 × List (BitVec 8))}
    {lo hi : Nat} {a : BitVec 64} (hhi : hi ≤ 2 ^ 64)
    (hs : SegsSortedIn lo hi segs) (halt : a.toNat < lo) :
    lookupCodeSeg segs a = none := by
  induction segs generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨base, bs⟩
    rcases hs with ⟨hlo, hlen, hrest⟩
    have hnot : ¬ (a - base).toNat < bs.length := by
      rw [sub_toNat_lt_iff (by omega)]; omega
    simp only [lookupCodeSeg, hnot, ↓reduceDIte]
    exact ih hrest (by omega)

private theorem lookupCodeSeg_some_bounds {segs : List (BitVec 64 × List (BitVec 8))}
    {lo hi : Nat} {a : BitVec 64} {b : BitVec 8} (hhi : hi ≤ 2 ^ 64)
    (hs : SegsSortedIn lo hi segs) (hl : lookupCodeSeg segs a = some b) :
    lo ≤ a.toNat ∧ a.toNat < hi := by
  induction segs generalizing lo with
  | nil => cases hl
  | cons p rest ih =>
    rcases p with ⟨base, bs⟩
    rcases hs with ⟨hlo, hlen, hrest⟩
    simp only [lookupCodeSeg] at hl
    split at hl
    · next h =>
      have := (sub_toNat_lt_iff (by omega)).mp h
      omega
    · have := ih hrest hl; omega

private theorem codeFragOfSegs_eq {segs : List (BitVec 64 × List (BitVec 8))}
    {lo hi : Nat} (hhi : hi ≤ 2 ^ 64) (hs : SegsSortedIn lo hi segs) :
    codeFragOfSegs segs =
      { codeMem := fun a => (lookupCodeSeg segs a).map (fun b => Iris.toAgree ⟨b⟩), os := {} } := by
  induction segs generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨base, bs⟩
    rcases hs with ⟨hlo, hlen, hrest⟩
    simp only [codeFragOfSegs, ih hrest]
    refine AtomSep.MachineFragCore.extLinux rfl rfl rfl (funext fun a => ?_) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hle64 : bs.length ≤ 2 ^ 64 := by omega
    change (fragCodeAtCore (Regs := MachineRegs) base bs).codeMem a •
        (lookupCodeSeg rest a).map (fun b => Iris.toAgree (DiscreteVal.mk b)) =
      (lookupCodeSeg ((base, bs) :: rest) a).map (fun b => Iris.toAgree (DiscreteVal.mk b))
    simp only [fragCodeAtCore, hle64, ↓reduceIte, lookupCodeSeg]
    by_cases hidx : (a - base).toNat < bs.length
    · have hb := (sub_toNat_lt_iff (by omega)).mp hidx
      have hr : lookupCodeSeg rest a = none := lookupCodeSeg_none_of_lt hhi hrest hb.2
      simp only [hidx, ↓reduceDIte, hr, Option.map_none, Option.map_some]
      rfl
    · simp only [hidx, ↓reduceDIte]
      cases lookupCodeSeg rest a <;> rfl

private theorem counterCodeSegs_sorted {acqWords relWords : List (BitVec 32)}
    (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    SegsSortedIn 0x1000 0x1800 (counterCodeSegs acqWords relWords) := by
  simp only [counterCodeSegs, SegsSortedIn, wordsToBytes_length,
    counterMainAddr, counterWorkerAddr, counterFailAddr, counterAcqAddr,
    counterRelAddr, counterSigAddr, counterWaitAddr,
    show counterMainWords.length = 26 from rfl,
    show counterWorkerWords.length = 13 from rfl,
    show counterFailWords.length = 3 from rfl,
    show futexLatchSignalWords.length = 7 from rfl,
    show futexLatchWaitWords.length = 11 from rfl,
    BitVec.toNat_ofNat]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by omega, by omega, by omega, by omega, by decide, by decide, by decide, trivial⟩

private def counterDataBytes : List (BitVec 8) :=
  leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32))

private def counterInitFrag (acqWords relWords : List (BitVec 32))
    (exclFails : List Bool) : MachineFrag :=
  let s0 := counterInitState acqWords relWords exclFails
  AtomSep.fragCpuProfile s0.cpu •
  (fragRegs (MachineRegs.ofState s0) •
  (fragTpidr .discard 0#64 •
  (fragSigAltStack {} •
  (fragSigMask 0#64 •
  (fragStdout [] •
  (fragStderr [] •
  (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries •
  (fragPtsTo counterLockAddr (.own 1) counterDataBytes •
   codeFragOfSegs (counterCodeSegs acqWords relWords)))))))))

private theorem counterInitFrag_exclMon {acqWords relWords : List (BitVec 32)}
    (exclFails : List Bool) (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    (counterInitFrag acqWords relWords exclFails).exclMon = some (.excl ⟨none⟩) := by
  have hcf := codeFragOfSegs_eq (by decide) (counterCodeSegs_sorted hacq hrel)
  simp only [counterInitFrag, hcf]
  rfl

private theorem counterInitFrag_hwMon {acqWords relWords : List (BitVec 32)}
    (exclFails : List Bool) (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    (counterInitFrag acqWords relWords exclFails).hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨AtomSep.cpuProfileToBits (counterInitState acqWords relWords exclFails).cpu⟩) } := by
  have hcf := codeFragOfSegs_eq (by decide) (counterCodeSegs_sorted hacq hrel)
  simp only [counterInitFrag, hcf]
  rfl

private theorem counterInitState_va (acqWords relWords : List (BitVec 32))
    (exclFails : List Bool) :
    UserVaMapped (counterInitState acqWords relWords exclFails).mem := by
  intro a hm
  dsimp only [counterInitState, Mem.perm, Mem.ofFn, counterInitPerm] at hm
  by_cases h1 : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800
  · change a.toNat < 2 ^ 48; omega
  · by_cases h2 : 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010
    · change a.toNat < 2 ^ 48; omega
    · simp only [h1, h2, ↓reduceIte] at hm
      cases hm

private theorem counterInitState_sig (acqWords relWords : List (BitVec 32))
    (exclFails : List Bool) :
    AtomSep.SigStateInvCore (counterInitState acqWords relWords exclFails).os :=
  ⟨show (0#64 &&& ~~~0#64) = 0#64 by decide,
   show (0#64 &&& ~~~SIGABRT_MASK) = 0#64 by decide,
   rfl⟩

private theorem counterInitState_rel {acqWords relWords : List (BitVec 32)}
    (exclFails : List Bool) (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    MachineRelProp (counterInitState acqWords relWords exclFails)
      (counterInitFrag acqWords relWords exclFails) := by
  have hsorted := counterCodeSegs_sorted hacq hrel
  have hhi : (0x1800 : Nat) ≤ 2 ^ 64 := by decide
  have hcf := codeFragOfSegs_eq hhi hsorted
  let s0 := counterInitState acqWords relWords exclFails
  have hfrag : counterInitFrag acqWords relWords exclFails =
      { regs := some (.excl ⟨MachineRegs.ofState s0⟩)
        tpidr := some (.discard, Iris.toAgree ⟨0#64⟩)
        dataMem := (fragPtsToCore (Regs := MachineRegs) counterLockAddr (.own 1)
          counterDataBytes).dataMem
        codeMem := fun a => (lookupCodeSeg (counterCodeSegs acqWords relWords) a).map
          (fun b => Iris.toAgree ⟨b⟩)
        os := {
          stdout := some (.excl ⟨.batch []⟩)
          stderr := some (.excl ⟨.batch []⟩)
          fsEntries := some (.discard, Iris.toAgree ⟨AtomSep.FsView.plain (AsmCore.Process.initFsState {}).entries⟩)
          sigAltStack := some (.excl ⟨{}⟩)
          sigMask := some (.excl ⟨0#64⟩) }
        exclMon := some (.excl ⟨none⟩)
        hwMon := { exclMonAddr := some (.excl ⟨none⟩),
                   cpuBits := some (Iris.toAgree ⟨AtomSep.cpuProfileToBits s0.cpu⟩) } } := by
    simp only [counterInitFrag, hcf, s0]
    refine AtomSep.MachineFragCore.extLinux rfl rfl (funext fun a => ?_) (funext fun a => ?_)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · change none • (none • (none • (none • (none • (none • (none • (none •
        ((fragPtsToCore (Regs := MachineRegs) counterLockAddr (.own 1) counterDataBytes).dataMem a •
         none)))))))) = _
      cases (fragPtsToCore (Regs := MachineRegs) counterLockAddr (.own 1) counterDataBytes).dataMem a <;>
        rfl
    · let cm : Option CodeCellUR :=
        (lookupCodeSeg (counterCodeSegs acqWords relWords) a).map
          (fun b => Iris.toAgree (DiscreteVal.mk b))
      change (none : Option CodeCellUR) • (none • (none • (none • (none • (none • (none • (none •
        (none • cm)))))))) = cm
      cases cm <;> rfl
  rw [hfrag]
  refine ⟨rfl, ⟨trivial, rfl⟩, ?_, ?_, (fun _ _ h => nomatch h), trivial, Nat.zero_le _,
    ⟨fun _ => AtomSep.fsOfdInv_initFsState {}, fun _ _ h => nomatch h⟩, Nat.zero_le _, trivial, ?_, ?_,
    ⟨trivial, ⟨.plain (AsmCore.Process.initFsState {}).entries, rfl, ⟨rfl, rfl, rfl⟩⟩⟩,
    AtomSep.vaSlotsRelCore_unit _ _, trivial, rfl, (fun _ h => nomatch h), rfl, trivial,
    (fun _ h => nomatch h), ⟨fun _ _ _ => Nat.le_refl 5, fun _ _ h => nomatch h⟩, (fun _ => trivial)⟩
  · -- dataMem
    intro a c hc
    have hdlen : counterDataBytes.length ≤ 2 ^ 64 := by decide
    simp only [fragPtsToCore, hdlen, ↓reduceIte] at hc
    split at hc
    · next hidx =>
      injection hc with hc; subst hc
      have hlen16 : counterDataBytes.length = 16 := rfl
      have hba : 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010 := by
        have := (sub_toNat_lt_iff (base := counterLockAddr) (len := 16) (by decide)).mp
          (hlen16 ▸ hidx)
        simpa [counterLockAddr] using this
      have hperm : s0.mem.perm a = some Perm.rw := by
        dsimp only [s0, counterInitState, Mem.perm, Mem.ofFn, counterInitPerm]
        simp only [show ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1800) by omega,
          hba, ↓reduceIte]
        rfl
      have hlf : s0.mem.isLazyFree a = false := by
        dsimp only [s0, counterInitState, Mem.isLazyFree, Mem.ofFn, counterInitPerm]
        simp only [show ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1800) by omega,
          hba, ↓reduceIte]
        rfl
      have hzero_seg : lookupCodeSeg (counterCodeSegs acqWords relWords) a = none := by
        cases hl : lookupCodeSeg (counterCodeSegs acqWords relWords) a with
        | none => rfl
        | some b =>
          have := lookupCodeSeg_some_bounds hhi hsorted hl; omega
      have hbyte0 : counterDataBytes[(a - counterLockAddr).toNat]'hidx = 0#8 :=
        (show ∀ j (hj : j < 16), counterDataBytes[j]'hj = 0#8 by decide) _ hidx
      have hr8 : s0.mem.read8 a = 0#8 := by
        change counterInitBytes acqWords relWords a = 0#8
        simp [counterInitBytes, hzero_seg]
      exact ⟨by trivial, 0#8, by rw [hbyte0], hlf, hr8, hperm⟩
    · cases hc
  · -- codeMem
    intro a ag hc
    cases hl : lookupCodeSeg (counterCodeSegs acqWords relWords) a with
    | none => simp [hl] at hc
    | some b =>
      simp only [hl, Option.map_some, Option.some.injEq] at hc
      subst hc
      have hba := lookupCodeSeg_some_bounds hhi hsorted hl
      have hperm : s0.mem.perm a = some Perm.rx := by
        dsimp only [s0, counterInitState, Mem.perm, Mem.ofFn, counterInitPerm]
        simp only [hba]
        rfl
      have hlf : s0.mem.isLazyFree a = false := by
        dsimp only [s0, counterInitState, Mem.isLazyFree, Mem.ofFn, counterInitPerm]
        simp only [hba]
        rfl
      have hr8 : s0.mem.read8 a = b := by
        change counterInitBytes acqWords relWords a = b
        simp [counterInitBytes, hl]
      exact ⟨b, rfl, hperm, hlf, hr8⟩
  · -- stdout
    exact ⟨show FsState.isStdioClosed (AsmCore.Process.initFsState {}) 1#64 = false
      by decide, ⟨_, rfl, rfl, rfl⟩, rfl⟩
  · -- stderr
    exact ⟨show FsState.isStdioClosed (AsmCore.Process.initFsState {}) 2#64 = false
      by decide, ⟨_, rfl, rfl, rfl⟩, rfl⟩

private theorem counterInitFrag_unpack {Extra : Nat → Iris.GFunctor}
    {acqWords relWords : List (BitVec 32)} (exclFails : List Bool)
    (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (counterInitFrag acqWords relWords exclFails)) ⊢
      iprop(mtCpuLse ∗
            regsOwnAt mainTid (MachineRegs.ofState (counterInitState acqWords relWords exclFails)) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
            ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 counterCellAddr (.own 1) 0#32 ∗
            ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
            codeWords counterMainAddr counterMainWords ∗
            codeWords counterWorkerAddr counterWorkerWords ∗
            codeWords counterFailAddr counterFailWords ∗
            codeWords counterAcqAddr acqWords ∗
            codeWords counterRelAddr relWords ∗
            codeWords counterSigAddr futexLatchSignalWords ∗
            codeWords counterWaitAddr futexLatchWaitWords) := by
  have hdata : fragPtsTo counterLockAddr (.own 1) counterDataBytes =
      fragPtsTo counterLockAddr (.own 1) (leBytes32 0#32) •
      (fragPtsTo (counterLockAddr + 4#64) (.own 1) (leBytes32 0#32) •
      (fragPtsTo counterCellAddr (.own 1) (leBytes32 0#32) •
       fragPtsTo counterDoneAddr (.own 1) (leBytes32 0#32))) := by
    unfold counterDataBytes
    rw [AtomSep.fragPtsTo_append (by decide),
        AtomSep.fragPtsTo_append (by decide),
        AtomSep.fragPtsTo_append (by decide)]
    rfl
  simp only [counterInitFrag, counterCodeSegs, codeFragOfSegs, hdata, atTid_op, ownMtFrag_op,
    atTid_unit, ownMtFrag_unit, ← mtCpuProfileOwn_eq, regsOwnAt_eq, tpidrOwnAt_eq, ptsTo32_eq]
  refine sep_mono (mtCpuLse_of_profile (Extra := Extra)
    (c := (counterInitState acqWords relWords exclFails).cpu) rfl) ?_
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
  refine sep_assoc.mp.trans (sep_mono .rfl (sep_assoc.mp.trans (sep_mono .rfl
    (sep_assoc.mp.trans (sep_mono .rfl (sep_mono .rfl ?_))))))
  exact sep_mono (codeWords_of_frag counterMainAddr counterMainWords (by decide))
    (sep_mono (codeWords_of_frag counterWorkerAddr counterWorkerWords (by decide))
    (sep_mono (codeWords_of_frag counterFailAddr counterFailWords (by decide))
    (sep_mono (codeWords_of_frag counterAcqAddr acqWords (by omega))
    (sep_mono (codeWords_of_frag counterRelAddr relWords (by omega))
    (sep_mono (codeWords_of_frag counterSigAddr futexLatchSignalWords (by decide))
      (sep_elim_left.trans (codeWords_of_frag counterWaitAddr futexLatchWaitWords (by decide))))))))

/-! ## 3. Generic 2-Thread Shared-Counter WP Proof (Over Any `IsLock`) -/

/-- Protected resource invariant for the shared counter: `counter = np + nc`, paired with
    one half of the parent's and child's `ghostHalf` contribution tokens. -/
def counterInv {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR Nat)]
    (γp γc : GName) : MtIPropFor Extra :=
  iprop(∃ (np nc : Nat),
    ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗
    ghostHalf γp np ∗ ghostHalf γc nc)

private def counterOsFrags {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗
        ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)))

private def counterSigFrags {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗
        ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)))

private theorem trunc_zext_32 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt; omega

private theorem writeReg_w32_x1 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 1#5) (v.zeroExtend 64) = { rb with x1 := v.zeroExtend 64 } := by
  change { rb with x1 := ((v.zeroExtend 64).truncate 32).zeroExtend 64 } = _
  rw [trunc_zext_32]

private theorem eval_add_w1_w1_1 (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) :
    evalPureWord? pc 0x11000421#32 rb =
      some (pc + 4#64, { rb with x1 := (v + 1#32).zeroExtend 64 }) := by
  have hval : (((rb.x1.truncate 32).zeroExtend 64).truncate 32 +
      ((1#12 : BitVec 12).zeroExtend 64).truncate 32) = v + 1#32 := by
    rw [hx1, trunc_zext_32, trunc_zext_32]; rfl
  change some (pc + 4#64, rb.writeReg .W32 (.gpr 1#5)
    ((((rb.x1.truncate 32).zeroExtend 64).truncate 32 +
      ((1#12 : BitVec 12).zeroExtend 64).truncate 32).zeroExtend 64)) = _
  rw [hval, writeReg_w32_x1]

private theorem eval_add_x0_x19_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000260#32 rb =
      some (pc + 4#64, { rb with x0 := rb.x19 }) := by
  change some (pc + 4#64, { rb with x0 := rb.x19 + 0#64 }) = _
  rw [BitVec.add_zero]

private theorem counterInv_intro {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] (γp γc : GName) (np nc : Nat) :
    iprop(ptsTo32 (Extra := Extra) counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗
          ghostHalf γp np ∗ ghostHalf γc nc) ⊢ counterInv γp γc :=
  (exists_intro (Ψ := fun nc' =>
    iprop(ptsTo32 (Extra := Extra) counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc')) ∗
          ghostHalf γp np ∗ ghostHalf γc nc')) nc).trans
    (exists_intro (Ψ := fun np' => iprop(∃ nc',
      ptsTo32 (Extra := Extra) counterCellAddr (.own 1) (BitVec.ofNat 32 (np' + nc')) ∗
      ghostHalf γp np' ∗ ghostHalf γc nc')) np)

private theorem counterInv_inc_parent {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] (γp γc : GName) :
    iprop(counterInv (Extra := Extra) γp γc ∗ ghostHalf γp 0) ⊢
      iprop(∃ v : BitVec 32, ptsTo32 counterCellAddr (.own 1) v ∗
        (ptsTo32 counterCellAddr (.own 1) (v + 1#32) -∗
          |==> iprop(counterInv γp γc ∗ ghostHalf γp 1))) := by
  unfold counterInv
  refine exists_elim_sep_l fun np => exists_elim_sep_l fun nc => ?_
  have hagree : iprop(ghostHalf (Extra := Extra) γp np ∗ ghostHalf γp 0) ⊢
      iprop(⌜np = 0⌝ ∗ ghostHalf γp np ∗ ghostHalf γp 0) :=
    (and_intro (ghostHalf_agree γp np 0) .rfl).trans persistent_and_sep.mp
  refine (entails_of_eq (by ac_rfl :
    iprop((ptsTo32 (Extra := Extra) counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗
           ghostHalf γp np ∗ ghostHalf γc nc) ∗ ghostHalf γp 0) =
    iprop((ghostHalf γp np ∗ ghostHalf γp 0) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗ ghostHalf γc nc))).trans ?_
  refine (sep_mono hagree .rfl).trans (sep_assoc.mp.trans (pure_elim_sep_l fun hnp => ?_))
  subst hnp
  refine (entails_of_eq (by ac_rfl :
    iprop((ghostHalf (Extra := Extra) γp 0 ∗ ghostHalf γp 0) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (0 + nc)) ∗ ghostHalf γc nc) =
    iprop(ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (0 + nc)) ∗
          (ghostHalf γp 0 ∗ ghostHalf γp 0 ∗ ghostHalf γc nc)))).trans ?_
  refine (sep_mono .rfl (wand_intro ?_)).trans
    (exists_intro (Ψ := fun v : BitVec 32 =>
      iprop(ptsTo32 (Extra := Extra) counterCellAddr (.own 1) v ∗
        (ptsTo32 counterCellAddr (.own 1) (v + 1#32) -∗
          |==> iprop(counterInv γp γc ∗ ghostHalf γp 1))))
      (BitVec.ofNat 32 (0 + nc)))
  have hadd : BitVec.ofNat 32 (0 + nc) + 1#32 = BitVec.ofNat 32 (1 + nc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd]
  refine bupd_step (ghostHalf_update (Extra := Extra) γp 0 0 1)
    (entails_of_eq (by ac_rfl :
      iprop((ghostHalf (Extra := Extra) γp 0 ∗ ghostHalf γp 0 ∗ ghostHalf γc nc) ∗
            ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (1 + nc))) =
      iprop((ghostHalf γp 0 ∗ ghostHalf γp 0) ∗
            (ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (1 + nc)) ∗ ghostHalf γc nc)))) ?_
  refine BIUpdate.intro.trans (BIUpdate.mono ?_)
  refine (entails_of_eq (by ac_rfl :
    iprop((ghostHalf (Extra := Extra) γp 1 ∗ ghostHalf γp 1) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (1 + nc)) ∗ ghostHalf γc nc) =
    iprop((ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (1 + nc)) ∗
           ghostHalf γp 1 ∗ ghostHalf γc nc) ∗ ghostHalf γp 1))).trans ?_
  exact sep_mono (counterInv_intro γp γc 1 nc) .rfl

private theorem counterInv_inc_child {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] (γp γc : GName) :
    iprop(counterInv (Extra := Extra) γp γc ∗ ghostHalf γc 0) ⊢
      iprop(∃ v : BitVec 32, ptsTo32 counterCellAddr (.own 1) v ∗
        (ptsTo32 counterCellAddr (.own 1) (v + 1#32) -∗
          |==> iprop(counterInv γp γc ∗ ghostHalf γc 1))) := by
  unfold counterInv
  refine exists_elim_sep_l fun np => exists_elim_sep_l fun nc => ?_
  have hagree : iprop(ghostHalf (Extra := Extra) γc nc ∗ ghostHalf γc 0) ⊢
      iprop(⌜nc = 0⌝ ∗ ghostHalf γc nc ∗ ghostHalf γc 0) :=
    (and_intro (ghostHalf_agree γc nc 0) .rfl).trans persistent_and_sep.mp
  refine (entails_of_eq (by ac_rfl :
    iprop((ptsTo32 (Extra := Extra) counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗
           ghostHalf γp np ∗ ghostHalf γc nc) ∗ ghostHalf γc 0) =
    iprop((ghostHalf γc nc ∗ ghostHalf γc 0) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗ ghostHalf γp np))).trans ?_
  refine (sep_mono hagree .rfl).trans (sep_assoc.mp.trans (pure_elim_sep_l fun hnc => ?_))
  subst hnc
  refine (entails_of_eq (by ac_rfl :
    iprop((ghostHalf (Extra := Extra) γc 0 ∗ ghostHalf γc 0) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + 0)) ∗ ghostHalf γp np) =
    iprop(ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + 0)) ∗
          (ghostHalf γc 0 ∗ ghostHalf γc 0 ∗ ghostHalf γp np)))).trans ?_
  refine (sep_mono .rfl (wand_intro ?_)).trans
    (exists_intro (Ψ := fun v : BitVec 32 =>
      iprop(ptsTo32 (Extra := Extra) counterCellAddr (.own 1) v ∗
        (ptsTo32 counterCellAddr (.own 1) (v + 1#32) -∗
          |==> iprop(counterInv γp γc ∗ ghostHalf γc 1))))
      (BitVec.ofNat 32 (np + 0)))
  have hadd : BitVec.ofNat 32 (np + 0) + 1#32 = BitVec.ofNat 32 (np + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd]
  refine bupd_step (ghostHalf_update (Extra := Extra) γc 0 0 1)
    (entails_of_eq (by ac_rfl :
      iprop((ghostHalf (Extra := Extra) γc 0 ∗ ghostHalf γc 0 ∗ ghostHalf γp np) ∗
            ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + 1))) =
      iprop((ghostHalf γc 0 ∗ ghostHalf γc 0) ∗
            (ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + 1)) ∗ ghostHalf γp np)))) ?_
  refine BIUpdate.intro.trans (BIUpdate.mono ?_)
  refine (entails_of_eq (by ac_rfl :
    iprop((ghostHalf (Extra := Extra) γc 1 ∗ ghostHalf γc 1) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + 1)) ∗ ghostHalf γp np) =
    iprop((ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + 1)) ∗
           ghostHalf γp np ∗ ghostHalf γc 1) ∗ ghostHalf γc 1))).trans ?_
  exact sep_mono (counterInv_intro γp γc np 1) .rfl

private theorem counterInv_read_two {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)] (γp γc : GName) :
    iprop(counterInv (Extra := Extra) γp γc ∗ ghostHalf γp 1 ∗ ghostHalf γc 1) ⊢
      iprop(ptsTo32 counterCellAddr (.own 1) 2#32 ∗ ghostHalf γp 1 ∗ ghostHalf γc 1) := by
  unfold counterInv
  refine exists_elim_sep_l fun np => exists_elim_sep_l fun nc => ?_
  have hgp : iprop(ghostHalf (Extra := Extra) γp np ∗ ghostHalf γp 1) ⊢
      iprop(⌜np = 1⌝ ∗ ghostHalf γp np) :=
    (and_intro (ghostHalf_agree γp np 1) sep_elim_left).trans persistent_and_sep.mp
  have hgc : iprop(ghostHalf (Extra := Extra) γc nc ∗ ghostHalf γc 1) ⊢
      iprop(⌜nc = 1⌝ ∗ ghostHalf γc nc) :=
    (and_intro (ghostHalf_agree γc nc 1) sep_elim_left).trans persistent_and_sep.mp
  refine (entails_of_eq (by ac_rfl :
    iprop((ptsTo32 (Extra := Extra) counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc)) ∗
           ghostHalf γp np ∗ ghostHalf γc nc) ∗ ghostHalf γp 1 ∗ ghostHalf γc 1) =
    iprop((ghostHalf γp np ∗ ghostHalf γp 1) ∗ (ghostHalf γc nc ∗ ghostHalf γc 1) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (np + nc))))).trans ?_
  refine (sep_mono hgp (sep_mono hgc .rfl)).trans ?_
  refine sep_assoc.mp.trans (pure_elim_sep_l fun hnp => ?_)
  subst hnp
  refine (entails_of_eq (by ac_rfl :
    iprop(ghostHalf (Extra := Extra) γp 1 ∗ (⌜nc = 1⌝ ∗ ghostHalf γc nc) ∗
          ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (1 + nc))) =
    iprop(⌜nc = 1⌝ ∗ ptsTo32 counterCellAddr (.own 1) (BitVec.ofNat 32 (1 + nc)) ∗
          ghostHalf γp 1 ∗ ghostHalf γc nc))).trans ?_
  exact pure_elim_sep_l fun hnc => by subst hnc; exact .rfl

/-- Shared 8-instruction lock-protected increment (`acquire; *counter += 1; release`). -/
private theorem wpStop_counter_inc {Extra : Nat → Iris.GFunctor}
    {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {γ : Handle}
    {base pc : BitVec 64} {ws : List (BitVec 32)} {i0 : Nat}
    {blAcqW blRelW : BitVec 32} {rb : MachineRegs}
    {R Tok Tok' F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hpc0 : pc = base + BitVec.ofNat 64 (4 * i0))
    (hw0 : ws[i0]? = some 0xd2840000#32)
    (hw1 : ws[i0 + 1]? = some blAcqW)
    (hbl_acq : ∀ r : MachineRegs,
      evalPureWord? (pc + 4#64) blAcqW r = some (counterAcqAddr, { r with x30 := pc + 4#64 + 4#64 }))
    (hw2 : ws[i0 + 2]? = some 0xd2840100#32)
    (hw3 : ws[i0 + 3]? = some 0xb9400001#32)
    (hw4 : ws[i0 + 4]? = some 0x11000421#32)
    (hw5 : ws[i0 + 5]? = some 0xb9000001#32)
    (hw6 : ws[i0 + 6]? = some 0xd2840000#32)
    (hw7 : ws[i0 + 7]? = some blRelW)
    (hbl_rel : ∀ r : MachineRegs,
      evalPureWord? (pc + 28#64) blRelW r = some (counterRelAddr, { r with x30 := pc + 28#64 + 4#64 }))
    (hinc : iprop(R ∗ Tok) ⊢ iprop(∃ v : BitVec 32, ptsTo32 counterCellAddr (.own 1) v ∗
      (ptsTo32 counterCellAddr (.own 1) (v + 1#32) -∗ |==> iprop(R ∗ Tok'))))
    (hcont : ∀ rb' : MachineRegs,
      iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
            codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
            L.isLock N γ counterLockAddr R ∗ L.permit γ ∗ Tok' ∗ F) ⊢
        wpStop prog stop tid ⊤ (pc + 32#64)) :
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock N γ counterLockAddr R ∗ L.permit γ ∗ Tok ∗ F) ⊢
      wpStop prog stop tid ⊤ pc := by
  have haddr : ∀ d : Nat, pc + BitVec.ofNat 64 (4 * d) = base + BitVec.ofNat 64 (4 * (i0 + d)) := by
    intro d; rw [hpc0]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let LockPers : MtIPropFor Extra :=
    iprop(codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock N γ counterLockAddr R)
  have hLockPers_pers : Persistent LockPers := by dsimp only [LockPers]; infer_instance
  -- +0: movz x0, #0x2000; +4: bl acquire
  let rb1 : MachineRegs := { rb with x0 := counterLockAddr }
  refine wpStop_pure_step (pc' := pc + 4#64) (rb' := rb1) i0 hw0 hpc0 halign rfl ?_
  let rb2 : MachineRegs := { rb1 with x30 := pc + 4#64 + 4#64 }
  refine wpStop_pure_step (pc' := counterAcqAddr) (rb' := rb2)
    (i0 + 1) hw1 (haddr 1) (mod4_add halign (by decide)) (hbl_acq rb1) ?_
  -- Call `L.acquire`
  refine L.acquire_frame (γ := γ) (l := counterLockAddr) (R := R) (rb := rb2) (r := none)
    hthreads (by decide) N.sub_top rfl
    (F := iprop(codeWords base ws ∗ erasedTrace ∗ LockPers ∗ Tok ∗ F)) ?_ fun rb3 _ => ?_
  · have hdup : iprop(codeWords (Extra := Extra) counterAcqAddr L.acquireWords ∗
                      L.isLock N γ counterLockAddr R ∗ erasedTrace) ⊢
        iprop((codeWords counterAcqAddr L.acquireWords ∗ L.isLock N γ counterLockAddr R ∗ erasedTrace) ∗
              (codeWords counterAcqAddr L.acquireWords ∗ L.isLock N γ counterLockAddr R ∗ erasedTrace)) :=
      pers_dup _
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb2 ∗
            exclMonAt tid none ∗ codeWords counterAcqAddr L.acquireWords ∗
            codeWords counterRelAddr L.releaseWords ∗ L.isLock N γ counterLockAddr R ∗
            L.permit γ ∗ Tok ∗ F) =
      iprop((codeWords counterAcqAddr L.acquireWords ∗ L.isLock N γ counterLockAddr R ∗ erasedTrace) ∗
            codeWords base ws ∗ codeWords counterRelAddr L.releaseWords ∗
            regsOwnAt tid rb2 ∗ exclMonAt tid none ∗ L.permit γ ∗ Tok ∗ F))).trans ?_
    refine (sep_mono hdup .rfl).trans ?_
    dsimp only [LockPers]
    exact entails_of_eq (by ac_rfl)
  refine wpStop_congr_pc (by change pc + 4#64 + 4#64 = pc + 8#64; bv_omega) ?_
  -- Open counter invariant via `hinc`
  refine (entails_of_eq (by ac_rfl :
    iprop(regsOwnAt (Extra := Extra) tid rb3 ∗ exclMonAt tid none ∗ L.locked γ ∗ R ∗
          codeWords base ws ∗ erasedTrace ∗ LockPers ∗ Tok ∗ F) =
    iprop((R ∗ Tok) ∗ (codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
          exclMonAt tid none ∗ L.locked γ ∗ LockPers ∗ F)))).trans ?_
  refine (sep_mono hinc .rfl).trans (exists_elim_sep_l fun v => ?_)
  let KClose : MtIPropFor Extra := iprop(ptsTo32 counterCellAddr (.own 1) (v + 1#32) -∗ |==> (R ∗ Tok'))
  let MidF : MtIPropFor Extra := iprop(L.locked γ ∗ LockPers ∗ KClose ∗ F)
  -- +8: movz x0, #0x2008
  refine (entails_of_eq (by dsimp only [MidF]; ac_rfl :
    iprop((ptsTo32 (Extra := Extra) counterCellAddr (.own 1) v ∗ KClose) ∗
          (codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
           exclMonAt tid none ∗ L.locked γ ∗ LockPers ∗ F)) =
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
          ptsTo32 counterCellAddr (.own 1) v ∗ exclMonAt tid none ∗ MidF))).trans ?_
  let rb4 : MachineRegs := { rb3 with x0 := counterCellAddr }
  refine wpStop_pure_step (pc' := pc + 8#64 + 4#64) (rb' := rb4)
    (i0 + 2) hw2 (haddr 2) (mod4_add halign (by decide)) rfl ?_
  refine wpStop_congr_pc (by bv_omega : pc + 8#64 + 4#64 = pc + 12#64) ?_
  -- +12: ldr w1, [x0]
  refine wpStop_ldr32_step (rn := .gpr 0#5) (rt := .gpr 1#5) (off := 0#64)
    (ea := counterCellAddr) (v := v) (dq := .own 1)
    (i0 + 3) hw3 (haddr 3) (mod4_add halign (by decide)) (by decide) (by decide) rfl ?_
  rw [writeReg_w32_x1]
  refine wpStop_congr_pc (by bv_omega : pc + 12#64 + 4#64 = pc + 16#64) ?_
  -- +16: add w1, w1, #1
  let rb5 : MachineRegs := { rb4 with x1 := v.zeroExtend 64 }
  let rb6 : MachineRegs := { rb5 with x1 := (v + 1#32).zeroExtend 64 }
  refine wpStop_pure_step (pc' := pc + 16#64 + 4#64) (rb' := rb6)
    (i0 + 4) hw4 (haddr 4) (mod4_add halign (by decide))
    (eval_add_w1_w1_1 (pc + 16#64) rb5 v rfl) ?_
  refine wpStop_congr_pc (by bv_omega : pc + 16#64 + 4#64 = pc + 20#64) ?_
  -- +20: str w1, [x0]
  refine wpStop_str32_step (rn := .gpr 0#5) (rt := .gpr 1#5) (off := 0#64)
    (ea := counterCellAddr) (old := v) (r := none)
    (i0 + 5) hw5 (haddr 5) (mod4_add halign (by decide)) (by decide) (by decide) rfl ?_
  have htr : (rb6.readReg64 (.gpr 1#5)).truncate 32 = v + 1#32 := trunc_zext_32 (v + 1#32)
  rw [htr]
  refine wpStop_congr_pc (by bv_omega : pc + 20#64 + 4#64 = pc + 24#64) ?_
  -- Update ghost half-token and close `R`
  refine wpStop_bupd_step (A := iprop(|==> (R ∗ Tok'))) (B := iprop(R ∗ Tok')) .rfl
    (R := iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
                exclMonAt tid none ∗ L.locked γ ∗ LockPers ∗ F)) ?_ ?_
  · dsimp only [MidF]
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
            ptsTo32 counterCellAddr (.own 1) (v + 1#32) ∗ exclMonAt tid none ∗
            (L.locked γ ∗ LockPers ∗ KClose ∗ F)) =
      iprop((KClose ∗ ptsTo32 counterCellAddr (.own 1) (v + 1#32)) ∗
            (codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
             exclMonAt tid none ∗ L.locked γ ∗ LockPers ∗ F)))).trans ?_
    exact sep_mono wand_elim_left .rfl
  -- +24: movz x0, #0x2000; +28: bl release
  refine (entails_of_eq (by ac_rfl :
    iprop((R ∗ Tok') ∗ codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
          exclMonAt tid none ∗ L.locked γ ∗ LockPers ∗ F) =
    iprop(codeWords base ws ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
          exclMonAt tid none ∗ L.locked γ ∗ R ∗ Tok' ∗ LockPers ∗ F))).trans ?_
  let rb7 : MachineRegs := { rb6 with x0 := counterLockAddr }
  refine wpStop_pure_step (pc' := pc + 24#64 + 4#64) (rb' := rb7)
    (i0 + 6) hw6 (haddr 6) (mod4_add halign (by decide)) rfl ?_
  refine wpStop_congr_pc (by bv_omega : pc + 24#64 + 4#64 = pc + 28#64) ?_
  let rb8 : MachineRegs := { rb7 with x30 := pc + 28#64 + 4#64 }
  refine wpStop_pure_step (pc' := counterRelAddr) (rb' := rb8)
    (i0 + 7) hw7 (haddr 7) (mod4_add halign (by decide)) (hbl_rel rb7) ?_
  refine L.release_frame_div (γ := γ) (l := counterLockAddr) (R := R) (rb := rb8) (r := none)
    hthreads (by decide) N.sub_top rfl
    (F := iprop(codeWords base ws ∗ erasedTrace ∗ LockPers ∗ Tok' ∗ F)) ?_ fun rb9 _ => ?_
  · have hdup : iprop(codeWords (Extra := Extra) counterRelAddr L.releaseWords ∗
                      L.isLock N γ counterLockAddr R ∗ erasedTrace) ⊢
        iprop((codeWords counterRelAddr L.releaseWords ∗ L.isLock N γ counterLockAddr R ∗ erasedTrace) ∗
              (codeWords counterRelAddr L.releaseWords ∗ L.isLock N γ counterLockAddr R ∗ erasedTrace)) :=
      pers_dup _
    refine (entails_of_eq (by dsimp only [LockPers]; ac_rfl :
      iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
            exclMonAt tid none ∗ L.locked γ ∗ R ∗ Tok' ∗ LockPers ∗ F) =
      iprop((codeWords counterRelAddr L.releaseWords ∗ L.isLock N γ counterLockAddr R ∗ erasedTrace) ∗
            codeWords base ws ∗ codeWords counterAcqAddr L.acquireWords ∗
            regsOwnAt tid rb8 ∗ exclMonAt tid none ∗ L.locked γ ∗ R ∗ Tok' ∗ F))).trans ?_
    refine (sep_mono hdup .rfl).trans ?_
    dsimp only [LockPers]
    exact entails_of_eq (by ac_rfl)
  refine wpStop_congr_pc (by change pc + 28#64 + 4#64 = pc + 32#64; bv_omega) ?_
  dsimp only [LockPers]
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb9)

/-- Worker thread (`tid = 2`) WP from `0x1014` (`cbz x0, worker`) through increment,
    latch signal, and `SYS_exit(0)`. -/
private theorem counter_worker_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR]
    {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} (hchild : 2 ≤ childTid)
    {lockNs latchNs : AtomSep.MtIris.Namespace} {γl : Handle} {γp γc : GName} {γd : LatchHandle}
    {rbc0 : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (hx0 : rbc0.x0 = 0#64) :
    iprop(codeWords counterMainAddr counterMainWords ∗
          codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          erasedTrace ∗ regsOwnAt childTid rbc0 ∗ exclMonAt childTid none ∗
          L.permit γl ∗ ghostHalf γc 0 ∗ latchSignaler γd) ⊢
      wpStop prog stop childTid ⊤ 0x1014#64 := by
  let Rest0 : MtIPropFor Extra :=
    iprop(codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          exclMonAt childTid none ∗ L.permit γl ∗ ghostHalf γc 0 ∗ latchSignaler γd)
  refine (entails_of_eq (by dsimp only [Rest0]; ac_rfl :
    iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗
          codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          erasedTrace ∗ regsOwnAt childTid rbc0 ∗ exclMonAt childTid none ∗
          L.permit γl ∗ ghostHalf γc 0 ∗ latchSignaler γd) =
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt childTid rbc0 ∗ Rest0))).trans ?_
  -- 0x1014: cbz x0, #0xec (-> 0x1100)
  have hcbz : evalPureWord? 0x1014#64 0xb4000760#32 rbc0 = some (counterWorkerAddr, rbc0) := by
    change some (if rbc0.x0 == 0#64 then 0x1014#64 + 0xec#64 else _, rbc0) = _
    rw [hx0]; rfl
  refine wpStop_pure_step 5 rfl (by decide) (by decide) hcbz ?_
  -- 0x1100..0x111c: acquire; *counter += 1; release
  let SigBundle : MtIPropFor Extra :=
    iprop(codeWords counterSigAddr futexLatchSignalWords ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          latchSignaler γd)
  refine (entails_of_eq (by dsimp only [Rest0, SigBundle]; ac_rfl :
    iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt childTid rbc0 ∗ Rest0) =
    iprop((codeWords counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗ regsOwnAt childTid rbc0 ∗
           exclMonAt childTid none ∗ codeWords counterAcqAddr L.acquireWords ∗
           codeWords counterRelAddr L.releaseWords ∗
           L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
           L.permit γl ∗ ghostHalf γc 0 ∗ SigBundle) ∗
          codeWords counterMainAddr counterMainWords))).trans ?_
  refine sep_elim_left.trans ?_
  refine wpStop_counter_inc L (base := counterWorkerAddr) (ws := counterWorkerWords) (i0 := 0)
    (rb := rbc0) (γ := γl) (N := lockNs) (F := SigBundle)
    hthreads (by decide) (by decide)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    (counterInv_inc_child (Extra := Extra) γp γc) fun rbc1 => ?_
  refine wpStop_congr_pc (by decide : counterWorkerAddr + 32#64 = 0x1120#64) ?_
  -- Drop lock resources, keep worker code + erasedTrace + regs + exclMon + ghostHalf γc 1 + SigBundle
  refine (entails_of_eq (by ac_rfl :
    iprop(codeWords (Extra := Extra) counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗
          regsOwnAt childTid rbc1 ∗ exclMonAt childTid none ∗
          codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          L.permit γl ∗ ghostHalf γc 1 ∗ SigBundle) =
    iprop((codeWords counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗ regsOwnAt childTid rbc1 ∗
           exclMonAt childTid none ∗ ghostHalf γc 1 ∗ SigBundle) ∗
          (codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
           L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ L.permit γl)))).trans ?_
  refine sep_elim_left.trans ?_
  -- 0x1120: movz x0, #0x200c; 0x1124: bl latch_signal
  let rbc2 : MachineRegs := { rbc1 with x0 := counterDoneAddr }
  refine wpStop_pure_step (pc' := 0x1124#64) (rb' := rbc2) 8 rfl (by decide) (by decide) rfl ?_
  let rbc3 : MachineRegs := { rbc2 with x30 := 0x1128#64 }
  refine wpStop_pure_step (pc' := counterSigAddr) (rb' := rbc3) 9 rfl (by decide) (by decide) rfl ?_
  refine futexLatch_signal_frame_div (γ := γd) (l := counterDoneAddr) (P := ghostHalf γc 1)
    (rb := rbc3) (r := none)
    hthreads (by decide) latchNs.sub_top rfl
    (F := iprop(codeWords counterWorkerAddr counterWorkerWords ∗ erasedTrace)) ?_ fun rbc4 _ => ?_
  · dsimp only [SigBundle]
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗
            regsOwnAt childTid rbc3 ∗ exclMonAt childTid none ∗ ghostHalf γc 1 ∗
            codeWords counterSigAddr futexLatchSignalWords ∗
            isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗ latchSignaler γd) =
      iprop(erasedTrace ∗
            (codeWords counterSigAddr futexLatchSignalWords ∗
             isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
             regsOwnAt childTid rbc3 ∗ exclMonAt childTid none ∗ latchSignaler γd ∗ ghostHalf γc 1 ∗
             codeWords counterWorkerAddr counterWorkerWords)))).trans ?_
    exact (sep_mono (pers_dup erasedTrace) .rfl).trans (entails_of_eq (by ac_rfl))
  -- 0x1128: movz x0, #0; 0x112c: movz x8, #93; 0x1130: svc #0 (SYS_exit)
  change _ ⊢ wpStop prog stop childTid ⊤ 0x1128#64
  refine (entails_of_eq (by ac_rfl :
    iprop(regsOwnAt (Extra := Extra) childTid rbc4 ∗ exclMonAt childTid none ∗
          codeWords counterWorkerAddr counterWorkerWords ∗ erasedTrace) =
    iprop((codeWords counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗ regsOwnAt childTid rbc4) ∗
          exclMonAt childTid none))).trans ?_
  refine sep_elim_left.trans ?_
  refine (sep_emp.mpr.trans (entails_of_eq (by ac_rfl :
    iprop((codeWords (Extra := Extra) counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗
           regsOwnAt childTid rbc4) ∗ emp) =
    iprop(codeWords counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗
          regsOwnAt childTid rbc4 ∗ emp)))).trans ?_
  let rbc5 : MachineRegs := { rbc4 with x0 := 0#64 }
  refine wpStop_pure_step (pc' := 0x112c#64) (rb' := rbc5) 10 rfl (by decide) (by decide) rfl ?_
  let rbc6 : MachineRegs := { rbc5 with x8 := 93#64 }
  refine wpStop_pure_step (pc' := 0x1130#64) (rb' := rbc6) 11 rfl (by decide) (by decide) rfl ?_
  refine Entails.trans ?_ (wpStop_exit_thread (Extra := Extra) (rb := rbc6)
    hthreads (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl)
  refine (entails_of_eq (by ac_rfl :
    iprop(codeWords (Extra := Extra) counterWorkerAddr counterWorkerWords ∗ erasedTrace ∗
          regsOwnAt childTid rbc6 ∗ emp) =
    iprop((codeWords counterWorkerAddr counterWorkerWords ∗ regsOwnAt childTid rbc6 ∗ erasedTrace) ∗
          emp))).trans ?_
  exact sep_elim_left.trans (sep_mono
    (codeWords_lookup 12 rfl (by decide : 0x1130#64 = counterWorkerAddr + BitVec.ofNat 64 (4 * 12)))
    .rfl)

/-- Parent thread (`mainTid = 1`) WP on the `clone`-success path (`2 ≤ retTid < PID_MAX_LIMIT`). -/
private theorem counter_parent_ok_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR]
    {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {lockNs latchNs : AtomSep.MtIris.Namespace} {γl : Handle} {γp γc : GName} {γd : LatchHandle}
    {rbp0 : MachineRegs} {retTid : Tid}
    (hthreads : prog.threading = .multiThread)
    (hx0 : rbp0.x0 = BitVec.ofNat 64 retTid)
    (hret : 2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT)
    (hmulti : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      Φ_exit ms' (.exited {
        exitCode := 2#64, signal := none, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(codeWords counterMainAddr counterMainWords ∗
          erasedTrace ∗ regsOwnAt mainTid rbp0 ∗ exclMonAt mainTid none ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          L.permit γl ∗ ghostHalf γp 0 ∗
          codeWords counterWaitAddr futexLatchWaitWords ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          latchWaiter γd ∗ multiThreaded ∗ counterOsFrags) ⊢
      wpStop prog (termStop Φ_exit) mainTid ⊤ 0x1014#64 := by
  let WaitBundle : MtIPropFor Extra :=
    iprop(codeWords counterWaitAddr futexLatchWaitWords ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          latchWaiter γd)
  let ExitBundle : MtIPropFor Extra := iprop(multiThreaded ∗ counterOsFrags)
  -- 0x1014: cbz x0, #0xec (not taken -> 0x1018)
  have hcbz : evalPureWord? 0x1014#64 0xb4000760#32 rbp0 = some (0x1018#64, rbp0) := by
    change some (if rbp0.x0 == 0#64 then _ else 0x1014#64 + 4#64, rbp0) = _
    have hne : (BitVec.ofNat 64 retTid == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have hv := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hret.2 (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
      change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hret.1)) (by decide)
    rw [hx0, hne]; rfl
  refine wpStop_pure_step 5 rfl (by decide) (by decide) hcbz ?_
  -- 0x1018: tbnz x0, #63, #0x1e8 (not taken -> 0x101c)
  have htbnz : evalPureWord? 0x1018#64 0xb7f80f40#32 rbp0 = some (0x101c#64, rbp0) := by
    change some (if (rbp0.x0.getLsbD 63 == true) then _ else 0x1018#64 + 4#64, rbp0) = _
    have hbit : (BitVec.ofNat 64 retTid).getLsbD 63 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hret.2 (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
      exact Nat.testBit_lt_two_pow (Nat.lt_trans hret.2 (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
    rw [hx0, hbit]; rfl
  refine wpStop_pure_step 6 rfl (by decide) (by decide) htbnz ?_
  -- 0x101c..0x1038: acquire; *counter += 1; release (updates `γp : 0 -> 1`)
  refine (entails_of_eq (by dsimp only [WaitBundle, ExitBundle]; ac_rfl :
    iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rbp0 ∗ exclMonAt mainTid none ∗
          codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          L.permit γl ∗ ghostHalf γp 0 ∗
          codeWords counterWaitAddr futexLatchWaitWords ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
          latchWaiter γd ∗ multiThreaded ∗ counterOsFrags) =
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rbp0 ∗ exclMonAt mainTid none ∗
          codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          L.permit γl ∗ ghostHalf γp 0 ∗ (WaitBundle ∗ ExitBundle)))).trans ?_
  refine wpStop_counter_inc L (base := counterMainAddr) (ws := counterMainWords) (i0 := 7)
    (rb := rbp0) (γ := γl) (N := lockNs) (F := iprop(WaitBundle ∗ ExitBundle))
    hthreads (by decide) (by decide)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    (counterInv_inc_parent (Extra := Extra) γp γc) fun rbp1 => ?_
  refine wpStop_congr_pc (by decide : 0x101c#64 + 32#64 = 0x103c#64) ?_
  -- 0x103c: movz x0, #0x200c; 0x1040: bl latch_wait (receives `ghostHalf γc 1`)
  let rbp2 : MachineRegs := { rbp1 with x0 := counterDoneAddr }
  refine wpStop_pure_step (pc' := 0x1040#64) (rb' := rbp2) 15 rfl (by decide) (by decide) rfl ?_
  let rbp3 : MachineRegs := { rbp2 with x30 := 0x1044#64 }
  refine wpStop_pure_step (pc' := counterWaitAddr) (rb' := rbp3) 16 rfl (by decide) (by decide) rfl ?_
  let AfterWaitF : MtIPropFor Extra :=
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗ exclMonAt mainTid none ∗
          codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          L.permit γl ∗ ghostHalf γp 1 ∗ ExitBundle)
  refine futexLatch_wait_frame (γ := γd) (l := counterDoneAddr) (P := ghostHalf γc 1) (rb := rbp3)
    hthreads (by decide) latchNs.sub_top rfl (F := AfterWaitF) ?_ fun rbp4 _ => ?_
  · dsimp only [WaitBundle, AfterWaitF]
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
            regsOwnAt mainTid rbp3 ∗ exclMonAt mainTid none ∗
            codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
            L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
            L.permit γl ∗ ghostHalf γp 1 ∗
            (codeWords counterWaitAddr futexLatchWaitWords ∗
             isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗ latchWaiter γd) ∗
            ExitBundle) =
      iprop(erasedTrace ∗
            (codeWords counterWaitAddr futexLatchWaitWords ∗
             isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
             regsOwnAt mainTid rbp3 ∗ latchWaiter γd ∗
             codeWords counterMainAddr counterMainWords ∗ exclMonAt mainTid none ∗
             codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
             L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
             L.permit γl ∗ ghostHalf γp 1 ∗ ExitBundle)))).trans ?_
    exact (sep_mono (pers_dup erasedTrace) .rfl).trans (entails_of_eq (by ac_rfl))
  change _ ⊢ wpStop prog (termStop Φ_exit) mainTid ⊤ 0x1044#64
  -- 0x1044: movz x0, #0x2000; 0x1048: bl acquire
  refine (entails_of_eq (by dsimp only [AfterWaitF]; ac_rfl :
    iprop(regsOwnAt (Extra := Extra) mainTid rbp4 ∗ ghostHalf γc 1 ∗ AfterWaitF) =
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗ regsOwnAt mainTid rbp4 ∗
          exclMonAt mainTid none ∗ codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          L.permit γl ∗ ghostHalf γp 1 ∗ ghostHalf γc 1 ∗ ExitBundle))).trans ?_
  let rbp5 : MachineRegs := { rbp4 with x0 := counterLockAddr }
  refine wpStop_pure_step (pc' := 0x1048#64) (rb' := rbp5) 17 rfl (by decide) (by decide) rfl ?_
  let rbp6 : MachineRegs := { rbp5 with x30 := 0x104c#64 }
  refine wpStop_pure_step (pc' := counterAcqAddr) (rb' := rbp6) 18 rfl (by decide) (by decide) rfl ?_
  let AfterAcqF : MtIPropFor Extra :=
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
          codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          ghostHalf γp 1 ∗ ghostHalf γc 1 ∗ ExitBundle)
  refine L.acquire_frame (γ := γl) (l := counterLockAddr) (R := counterInv γp γc)
    (rb := rbp6) (r := none) hthreads (by decide) lockNs.sub_top rfl (F := AfterAcqF) ?_
    fun rbp7 _ => ?_
  · have hdup : iprop(L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ erasedTrace) ⊢
        iprop((L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ erasedTrace) ∗
              (L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ erasedTrace)) :=
      pers_dup _
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
            regsOwnAt mainTid rbp6 ∗ exclMonAt mainTid none ∗
            codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
            L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
            L.permit γl ∗ ghostHalf γp 1 ∗ ghostHalf γc 1 ∗ ExitBundle) =
      iprop((L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ erasedTrace) ∗
            codeWords counterAcqAddr L.acquireWords ∗ regsOwnAt mainTid rbp6 ∗
            exclMonAt mainTid none ∗ L.permit γl ∗
            codeWords counterMainAddr counterMainWords ∗ codeWords counterRelAddr L.releaseWords ∗
            ghostHalf γp 1 ∗ ghostHalf γc 1 ∗ ExitBundle))).trans ?_
    exact (sep_mono hdup .rfl).trans (entails_of_eq (by dsimp only [AfterAcqF]; ac_rfl))
  change _ ⊢ wpStop prog (termStop Φ_exit) mainTid ⊤ 0x104c#64
  -- Deduce `counter = 2#32` via `counterInv_read_two`
  let RelF : MtIPropFor Extra :=
    iprop(exclMonAt mainTid none ∗ L.locked γl ∗ codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ ExitBundle)
  refine (entails_of_eq (by dsimp only [AfterAcqF, RelF]; ac_rfl :
    iprop(regsOwnAt (Extra := Extra) mainTid rbp7 ∗ exclMonAt mainTid none ∗ L.locked γl ∗
          counterInv γp γc ∗ AfterAcqF) =
    iprop((counterInv γp γc ∗ ghostHalf γp 1 ∗ ghostHalf γc 1) ∗
          codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rbp7 ∗ RelF))).trans ?_
  refine (sep_mono (counterInv_read_two γp γc) .rfl).trans ?_
  refine (entails_of_eq (by ac_rfl :
    iprop((ptsTo32 (Extra := Extra) counterCellAddr (.own 1) 2#32 ∗ ghostHalf γp 1 ∗ ghostHalf γc 1) ∗
          codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rbp7 ∗ RelF) =
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗ regsOwnAt mainTid rbp7 ∗
          ptsTo32 counterCellAddr (.own 1) 2#32 ∗ ghostHalf γp 1 ∗ ghostHalf γc 1 ∗ RelF))).trans ?_
  -- 0x104c: movz x0, #0x2008; 0x1050: ldr w19, [x0]
  let rbp8 : MachineRegs := { rbp7 with x0 := counterCellAddr }
  refine wpStop_pure_step (pc' := 0x1050#64) (rb' := rbp8) 19 rfl (by decide) (by decide) rfl ?_
  refine wpStop_ldr32_step (rn := .gpr 0#5) (rt := .gpr 19#5) (off := 0#64)
    (ea := counterCellAddr) (v := 2#32) (dq := .own 1)
    20 rfl (by decide) (by decide) (by decide) (by decide) rfl ?_
  let rbp9 : MachineRegs := { rbp8 with x19 := 2#64 }
  have hwr19 : rbp8.writeReg .W32 (.gpr 19#5) ((2#32).zeroExtend 64) = rbp9 := rfl
  rw [hwr19]
  refine wpStop_congr_pc (by decide : 0x1050#64 + 4#64 = 0x1054#64) ?_
  -- 0x1054: movz x0, #0x2000; 0x1058: bl release (preserves callee-saved `x19 = 2`)
  let rbp10 : MachineRegs := { rbp9 with x0 := counterLockAddr }
  refine wpStop_pure_step (pc' := 0x1058#64) (rb' := rbp10) 21 rfl (by decide) (by decide) rfl ?_
  let rbp11 : MachineRegs := { rbp10 with x30 := 0x105c#64 }
  refine wpStop_pure_step (pc' := counterRelAddr) (rb' := rbp11) 22 rfl (by decide) (by decide) rfl ?_
  refine L.release_frame_div (γ := γl) (l := counterLockAddr) (R := counterInv γp γc)
    (rb := rbp11) (r := none) hthreads (by decide) lockNs.sub_top rfl
    (F := iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗ ExitBundle)) ?_
    fun rbp12 hpres => ?_
  · dsimp only [RelF]
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
            regsOwnAt mainTid rbp11 ∗ ptsTo32 counterCellAddr (.own 1) 2#32 ∗
            ghostHalf γp 1 ∗ ghostHalf γc 1 ∗
            exclMonAt mainTid none ∗ L.locked γl ∗ codeWords counterRelAddr L.releaseWords ∗
            L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ ExitBundle) =
      iprop(erasedTrace ∗
            (ptsTo32 counterCellAddr (.own 1) 2#32 ∗ ghostHalf γp 1 ∗ ghostHalf γc 1) ∗
            codeWords counterRelAddr L.releaseWords ∗
            L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
            regsOwnAt mainTid rbp11 ∗ exclMonAt mainTid none ∗ L.locked γl ∗
            codeWords counterMainAddr counterMainWords ∗ ExitBundle))).trans ?_
    exact (sep_mono (pers_dup erasedTrace)
      (sep_mono (counterInv_intro γp γc 1 1) .rfl)).trans (entails_of_eq (by ac_rfl))
  change _ ⊢ wpStop prog (termStop Φ_exit) mainTid ⊤ 0x105c#64
  have hx19 : rbp12.x19 = 2#64 := hpres.x19_eq
  -- 0x105c: add x0, x19, #0; 0x1060: movz x8, #94; 0x1064: svc #0 (exit_group(2))
  refine (entails_of_eq (by ac_rfl :
    iprop(regsOwnAt (Extra := Extra) mainTid rbp12 ∗ exclMonAt mainTid none ∗ L.permit γl ∗
          codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗ ExitBundle) =
    iprop((codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
           regsOwnAt mainTid rbp12 ∗ ExitBundle) ∗
          (exclMonAt mainTid none ∗ L.permit γl)))).trans ?_
  refine sep_elim_left.trans ?_
  let rbp13 : MachineRegs := { rbp12 with x0 := rbp12.x19 }
  refine wpStop_pure_step (pc' := 0x105c#64 + 4#64) (rb' := rbp13)
    23 rfl (by decide) (by decide) (eval_add_x0_x19_0 0x105c#64 rbp12) ?_
  refine wpStop_congr_pc (by decide : 0x105c#64 + 4#64 = 0x1060#64) ?_
  let rbp14 : MachineRegs := { rbp13 with x8 := 94#64 }
  refine wpStop_pure_step (pc' := 0x1064#64) (rb' := rbp14) 24 rfl (by decide) (by decide) rfl ?_
  refine Entails.trans ?_ (wpStop_exit_group_multi (Extra := Extra) (rb := rbp14)
    (outBytes := []) (errBytes := []) (dq := .discard) (entries := (AsmCore.Process.initFsState {}).entries)
    hthreads (by decide) rfl fun ms' tr' _ => ?_)
  · dsimp only [ExitBundle, counterOsFrags]
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
            regsOwnAt mainTid rbp14 ∗ multiThreaded ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries))) =
      iprop(codeWords counterMainAddr counterMainWords ∗ regsOwnAt mainTid rbp14 ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
            multiThreaded ∗ erasedTrace))).trans ?_
    exact sep_mono (codeWords_lookup 25 rfl
      (by decide : 0x1064#64 = counterMainAddr + BitVec.ofNat 64 (4 * 25))) .rfl
  · have hcode : rbp14.x0 &&& 0xff#64 = 2#64 := by
      change rbp12.x19 &&& 0xff#64 = 2#64; rw [hx19]; decide
    simpa only [hcode] using hmulti ms' tr'

/-- Parent thread (`mainTid = 1`) WP on the `clone`-failure path (`x0 ∈ {-EAGAIN, -ENOMEM}`). -/
private theorem counter_parent_fail_wp {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rbf0 : MachineRegs} {err : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (hx0 : rbf0.x0 = err)
    (herr : err = -Arm64.EAGAIN ∨ err = -ENOMEM)
    (hsingle : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      Φ_exit ms' (.exited {
        exitCode := 11#64, signal := none, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rbf0 ∗ codeWords counterFailAddr counterFailWords ∗
          singleThread (.own 1) ∗ counterOsFrags) ⊢
      wpStop prog (termStop Φ_exit) mainTid ⊤ 0x1014#64 := by
  have hcbz : evalPureWord? 0x1014#64 0xb4000760#32 rbf0 = some (0x1018#64, rbf0) := by
    change some (if rbf0.x0 == 0#64 then _ else 0x1014#64 + 4#64, rbf0) = _
    rw [hx0]; rcases herr with rfl | rfl <;> rfl
  have htbnz : evalPureWord? 0x1018#64 0xb7f80f40#32 rbf0 = some (counterFailAddr, rbf0) := by
    change some (if (rbf0.x0.getLsbD 63 == true) then 0x1018#64 + 0x1e8#64 else _, rbf0) = _
    rw [hx0]
    rcases herr with rfl | rfl
    · rw [show ((-Arm64.EAGAIN).getLsbD 63 == true) = true by decide]; rfl
    · rw [show ((-ENOMEM).getLsbD 63 == true) = true by decide]; rfl
  -- 0x1014: cbz x0 (not taken); 0x1018: tbnz x0, #63 (-> 0x1200)
  refine wpStop_pure_step 5 rfl (by decide) (by decide) hcbz ?_
  refine wpStop_pure_step 6 rfl (by decide) (by decide) htbnz ?_
  -- Switch active code block from `main` to `fail`
  refine (entails_of_eq (by ac_rfl :
    iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rbf0 ∗ codeWords counterFailAddr counterFailWords ∗
          singleThread (.own 1) ∗ counterOsFrags) =
    iprop((codeWords counterFailAddr counterFailWords ∗ erasedTrace ∗ regsOwnAt mainTid rbf0 ∗
           singleThread (.own 1) ∗ counterOsFrags) ∗
          codeWords counterMainAddr counterMainWords))).trans ?_
  refine sep_elim_left.trans ?_
  -- 0x1200: movz x0, #11; 0x1204: movz x8, #94; 0x1208: svc #0
  let rbf1 : MachineRegs := { rbf0 with x0 := 11#64 }
  refine wpStop_pure_step (pc' := 0x1204#64) (rb' := rbf1) 0 rfl (by decide) (by decide) rfl ?_
  let rbf2 : MachineRegs := { rbf1 with x8 := 94#64 }
  refine wpStop_pure_step (pc' := 0x1208#64) (rb' := rbf2) 1 rfl (by decide) (by decide) rfl ?_
  refine Entails.trans ?_ (wpStop_exit_group_single (Extra := Extra) (rb := rbf2)
    (outBytes := []) (errBytes := []) (dq := .discard) (sdq := .own 1)
    (entries := (AsmCore.Process.initFsState {}).entries) hthreads (by decide) rfl fun ms' tr' _ => ?_)
  · dsimp only [counterOsFrags]
    refine (entails_of_eq (by ac_rfl :
      iprop(codeWords (Extra := Extra) counterFailAddr counterFailWords ∗ erasedTrace ∗
            regsOwnAt mainTid rbf2 ∗ singleThread (.own 1) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries))) =
      iprop(codeWords counterFailAddr counterFailWords ∗ regsOwnAt mainTid rbf2 ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
            singleThread (.own 1) ∗ erasedTrace))).trans ?_
    exact sep_mono (codeWords_lookup 2 rfl
      (by decide : 0x1208#64 = counterFailAddr + BitVec.ofNat 64 (4 * 2))) .rfl
  · have hcode : rbf2.x0 &&& 0xff#64 = 11#64 := by
      change 11#64 &&& 0xff#64 = 11#64; decide
    simpa only [hcode] using hsingle ms' tr'

/-- Generic WP proof of the 2-thread shared-counter program for **any**
    `L : IsLock (Extra := Extra) Handle`. -/
theorem counter_program_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR]
    {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb0 : MachineRegs}
    (hthreads : prog.threading = .multiThread)
    (halloc : ∀ (N : AtomSep.MtIris.Namespace) (R : MtIPropFor Extra),
      iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
        |={⊤, ⊤}=> iprop(∃ γ : Handle,
          L.isLock N γ counterLockAddr R ∗ L.permit γ ∗ L.permit γ))
    (hmulti : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      Φ_exit ms' (.exited {
        exitCode := 2#64, signal := none, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hsingle : ∀ (ms' : MtState) (tr' : List Arm64.Effect),
      Φ_exit ms' (.exited {
        exitCode := 11#64, signal := none, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(singleThread (Extra := Extra) (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
          mtCpuLse ∗ regsOwnAt mainTid rb0 ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ownMtFrag (atTid mainTid (fragStdout [])) ∗
          ownMtFrag (atTid mainTid (fragStderr [])) ∗
          ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
          ptsTo32 counterLockAddr (.own 1) 0#32 ∗
          ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
          ptsTo32 counterCellAddr (.own 1) 0#32 ∗
          ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
          codeWords counterMainAddr counterMainWords ∗
          codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterFailAddr counterFailWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          codeWords counterWaitAddr futexLatchWaitWords) ⊢
      |={⊤, ⊤}=> wpGen prog Φ_exit mainTid ⊤ counterMainAddr := by
  rw [wpGen_eq]
  let lockNs : AtomSep.MtIris.Namespace := nsLeft nsRoot
  let latchNs : AtomSep.MtIris.Namespace := nsRight nsRoot
  -- Group static resources upfront so every subsequent AC rearrangement stays tiny
  let CodeAll : MtIPropFor Extra :=
    iprop(codeWords counterMainAddr counterMainWords ∗
          codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterFailAddr counterFailWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          codeWords counterWaitAddr futexLatchWaitWords)
  let BaseRes : MtIPropFor Extra :=
    iprop(singleThread (Extra := Extra) (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
          regsOwnAt mainTid rb0 ∗ counterSigFrags ∗ counterOsFrags ∗ CodeAll)
  have hgroup0 :
      iprop(singleThread (Extra := Extra) (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
            mtCpuLse ∗ regsOwnAt mainTid rb0 ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
            ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 counterCellAddr (.own 1) 0#32 ∗
            ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
            codeWords counterMainAddr counterMainWords ∗
            codeWords counterWorkerAddr counterWorkerWords ∗
            codeWords counterFailAddr counterFailWords ∗
            codeWords counterAcqAddr L.acquireWords ∗
            codeWords counterRelAddr L.releaseWords ∗
            codeWords counterSigAddr futexLatchSignalWords ∗
            codeWords counterWaitAddr futexLatchWaitWords) ⊢
      iprop(BaseRes ∗ mtCpuLse ∗
            ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 counterCellAddr (.own 1) 0#32 ∗
            ptsTo32 counterDoneAddr (.own 1) 0#32) := by
    let DataAll : MtIPropFor Extra :=
      iprop(ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 counterCellAddr (.own 1) 0#32 ∗
            ptsTo32 counterDoneAddr (.own 1) 0#32)
    have hstep1 :
        iprop(tpidrOwnAt (Extra := Extra) mainTid .discard 0#64 ∗
              ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
              ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
              ownMtFrag (atTid mainTid (fragStdout [])) ∗
              ownMtFrag (atTid mainTid (fragStderr [])) ∗
              ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
              ptsTo32 counterLockAddr (.own 1) 0#32 ∗
              ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
              ptsTo32 counterCellAddr (.own 1) 0#32 ∗
              ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
              CodeAll) ⊢
        iprop((counterSigFrags ∗ counterOsFrags ∗ CodeAll) ∗ DataAll) := by
      -- Group `counterSigFrags` (3), `counterOsFrags` (3), `DataAll` (4), `CodeAll` (1)
      have h1 :
          iprop(tpidrOwnAt (Extra := Extra) mainTid .discard 0#64 ∗
                ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
                ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
                (ownMtFrag (atTid mainTid (fragStdout [])) ∗
                 ownMtFrag (atTid mainTid (fragStderr [])) ∗
                 ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
                 ptsTo32 counterLockAddr (.own 1) 0#32 ∗
                 ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
                 ptsTo32 counterCellAddr (.own 1) 0#32 ∗
                 ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
                 CodeAll)) ⊢
          iprop(counterSigFrags ∗
                (ownMtFrag (atTid mainTid (fragStdout [])) ∗
                 ownMtFrag (atTid mainTid (fragStderr [])) ∗
                 ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
                 ptsTo32 counterLockAddr (.own 1) 0#32 ∗
                 ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
                 ptsTo32 counterCellAddr (.own 1) 0#32 ∗
                 ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
                 CodeAll)) := by
        dsimp only [counterSigFrags]
        exact (sep_assoc.mpr.trans sep_assoc.mpr).trans (sep_mono sep_assoc.mp .rfl)
      have h2 :
          iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragStdout [])) ∗
                ownMtFrag (atTid mainTid (fragStderr [])) ∗
                ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
                (ptsTo32 counterLockAddr (.own 1) 0#32 ∗
                 ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
                 ptsTo32 counterCellAddr (.own 1) 0#32 ∗
                 ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
                 CodeAll)) ⊢
          iprop(counterOsFrags ∗ DataAll ∗ CodeAll) := by
        dsimp only [counterOsFrags, DataAll]
        exact entails_of_eq (by ac_rfl)
      exact h1.trans ((sep_mono .rfl h2).trans (entails_of_eq (by ac_rfl)))
    have hstep2 :
        iprop(singleThread (Extra := Extra) (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
              mtCpuLse ∗ regsOwnAt mainTid rb0 ∗ (counterSigFrags ∗ counterOsFrags ∗ CodeAll) ∗ DataAll) ⊢
        iprop(BaseRes ∗ mtCpuLse ∗ DataAll) := by
      dsimp only [BaseRes]
      exact entails_of_eq (by ac_rfl)
    exact (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl hstep1))))).trans hstep2
  refine hgroup0.trans ?_
  -- Allocate ghost half-tokens `γp`, `γc`, lock invariant `γl`, and join latch invariant `γd`
  refine fupd_exists_step (ghostHalf_alloc_fupd (Extra := Extra) ⊤ (0 : Nat))
    emp_sep.mpr fun γp => ?_
  refine fupd_exists_step (ghostHalf_alloc_fupd (Extra := Extra) ⊤ (0 : Nat))
    emp_sep.mpr fun γc => ?_
  refine fupd_exists_step (halloc lockNs (counterInv γp γc))
    (R := iprop(BaseRes ∗ ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
                ghostHalf γp 0 ∗ ghostHalf γc 0)) ?_ fun γl => ?_
  · refine (entails_of_eq (by ac_rfl :
      iprop((ghostHalf (Extra := Extra) γc 0 ∗ ghostHalf γc 0) ∗
            (ghostHalf γp 0 ∗ ghostHalf γp 0) ∗
            BaseRes ∗ mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 counterCellAddr (.own 1) 0#32 ∗
            ptsTo32 counterDoneAddr (.own 1) 0#32) =
      iprop((mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
             ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
             (ptsTo32 counterCellAddr (.own 1) 0#32 ∗ ghostHalf γp 0 ∗ ghostHalf γc 0)) ∗
            BaseRes ∗ ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
            ghostHalf γp 0 ∗ ghostHalf γc 0))).trans ?_
    exact sep_mono (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (counterInv_intro γp γc 0 0)))) .rfl
  refine fupd_exists_step
    (futexLatch_alloc (Extra := Extra) latchNs ⊤ (l := counterDoneAddr)
      (ghostHalf γc 1) (by decide) (by decide))
    (R := iprop((L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ L.permit γl ∗ L.permit γl) ∗
                BaseRes ∗ ghostHalf γp 0 ∗ ghostHalf γc 0))
    (entails_of_eq (by ac_rfl)) fun γd => ?_
  refine Iris.fupd_intro.trans (Iris.fupd_mono ?_)
  -- Arrange for the 4 setup instructions before `SYS_clone`
  let CodeRest : MtIPropFor Extra :=
    iprop(codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterFailAddr counterFailWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          codeWords counterWaitAddr futexLatchWaitWords)
  let SetupF : MtIPropFor Extra :=
    iprop(singleThread (.own 1) ∗ exclMonAt mainTid none ∗
          counterSigFrags ∗ counterOsFrags ∗ CodeRest ∗
          (L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ L.permit γl ∗ L.permit γl) ∗
          (isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
           latchSignaler γd ∗ latchWaiter γd) ∗
          ghostHalf γp 0 ∗ ghostHalf γc 0)
  refine (entails_of_eq (by dsimp only [BaseRes, CodeAll, SetupF, CodeRest]; ac_rfl :
    iprop((isFutexLatch (Extra := Extra) latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
           latchSignaler γd ∗ latchWaiter γd) ∗
          (L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗ L.permit γl ∗ L.permit γl) ∗
          BaseRes ∗ ghostHalf γp 0 ∗ ghostHalf γc 0) =
    iprop(codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb0 ∗ SetupF))).trans ?_
  -- 0x1000..0x100c: set up `SYS_clone(0x10f00, 0)`
  let rb1 : MachineRegs := { rb0 with x0 := 0x0f00#64 }
  refine wpStop_pure_step (pc' := 0x1004#64) (rb' := rb1) 0 rfl (by decide) (by decide) rfl ?_
  let rb2 : MachineRegs := { rb1 with x0 := 0x10f00#64 }
  have hmovk : evalPureWord? 0x1004#64 0xf2a00020#32 rb1 = some (0x1008#64, rb2) := by
    change some (0x1008#64, { rb1 with x0 :=
      (0x0f00#64 &&& ~~~(0xffff#64 <<< 16)) ||| ((1#16 : BitVec 16).zeroExtend 64 <<< 16) }) = _
    rw [show (0x0f00#64 &&& ~~~(0xffff#64 <<< 16)) ||| ((1#16 : BitVec 16).zeroExtend 64 <<< 16) =
      0x10f00#64 by decide]
  refine wpStop_pure_step (pc' := 0x1008#64) (rb' := rb2) 1 rfl (by decide) (by decide) hmovk ?_
  let rb3 : MachineRegs := { rb2 with x1 := 0#64 }
  refine wpStop_pure_step (pc' := 0x100c#64) (rb' := rb3) 2 rfl (by decide) (by decide) rfl ?_
  let rb4 : MachineRegs := { rb3 with x8 := 220#64 }
  refine wpStop_pure_step (pc' := 0x1010#64) (rb' := rb4) 3 rfl (by decide) (by decide) rfl ?_
  -- 0x1010: svc #0 (SYS_clone)
  refine Entails.trans ?_ (wpStop_clone_first (Extra := Extra) (rb := rb4)
    (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    hthreads (by decide) rfl
    (show (0x10f00#64 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED by decide)
    (show (0x10f00#64 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64 by decide)
    (show (0x10f00#64 &&& CLONE_PARENT_SETTID) = 0#64 by decide)
    (show (0x10f00#64 &&& CLONE_CHILD_CLEARTID) = 0#64 by decide))
  let PShared : MtIPropFor Extra :=
    iprop(erasedTrace ∗
          codeWords counterMainAddr counterMainWords ∗
          codeWords counterAcqAddr L.acquireWords ∗
          codeWords counterRelAddr L.releaseWords ∗
          L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
          isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1))
  let ChildOwn : MtIPropFor Extra :=
    iprop(codeWords counterWorkerAddr counterWorkerWords ∗
          codeWords counterSigAddr futexLatchSignalWords ∗
          L.permit γl ∗ ghostHalf γc 0 ∗ latchSignaler γd)
  let ParentOwn : MtIPropFor Extra :=
    iprop(exclMonAt mainTid none ∗ counterOsFrags ∗
          codeWords counterFailAddr counterFailWords ∗
          codeWords counterWaitAddr futexLatchWaitWords ∗
          L.permit γl ∗ ghostHalf γp 0 ∗ latchWaiter γd)
  have hPShared_dup3 : PShared ⊢ iprop(codeWord 0x1010#64 svc0WordU ∗ erasedTrace ∗ PShared ∗ PShared) := by
    have h1 : PShared ⊢ iprop(codeWord 0x1010#64 svc0WordU ∗ erasedTrace) := by
      dsimp only [PShared]
      refine (entails_of_eq (by ac_rfl :
        iprop(erasedTrace ∗ codeWords (Extra := Extra) counterMainAddr counterMainWords ∗
              codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
              L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
              isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1)) =
        iprop((codeWords counterMainAddr counterMainWords ∗ erasedTrace) ∗
              (codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
               L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
               isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1))))).trans ?_
      exact sep_elim_left.trans (sep_mono
        (codeWords_lookup (ws := counterMainWords) (w := svc0WordU) 4 rfl
          (by decide : 0x1010#64 = counterMainAddr + BitVec.ofNat 64 (4 * 4)))
        .rfl)
    exact (pers_dup PShared).trans ((sep_mono h1 (pers_dup PShared)).trans sep_assoc.mp)
  have hsplit_clone :
      iprop(codeWords (Extra := Extra) counterMainAddr counterMainWords ∗ erasedTrace ∗
            regsOwnAt mainTid rb4 ∗ SetupF) ⊢
      iprop(PShared ∗ regsOwnAt mainTid rb4 ∗ counterSigFrags ∗ singleThread (.own 1) ∗
            ChildOwn ∗ ParentOwn) := by
    dsimp only [SetupF, CodeRest, PShared, ChildOwn, ParentOwn]
    exact entails_of_eq (by ac_rfl)
  refine hsplit_clone.trans ((sep_mono hPShared_dup3 .rfl).trans ?_)
  dsimp only [counterSigFrags]
  refine (entails_of_eq (by ac_rfl :
    iprop((codeWord (Extra := Extra) 0x1010#64 svc0WordU ∗ erasedTrace ∗ PShared ∗ PShared) ∗
          regsOwnAt mainTid rb4 ∗
          (tpidrOwnAt mainTid .discard 0#64 ∗
           ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
           ownMtFrag (atTid mainTid (fragSigMask 0#64))) ∗
          singleThread (.own 1) ∗ ChildOwn ∗ ParentOwn) =
    iprop(codeWord 0x1010#64 svc0WordU ∗
          regsOwnAt mainTid rb4 ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          singleThread (.own 1) ∗ erasedTrace ∗
          (PShared ∗ ChildOwn) ∗ (PShared ∗ ParentOwn)))).trans ?_
  refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono
      (forall_intro fun childTid => wand_intro (sep_comm.mp.trans (pure_elim_sep_l fun hchild => wand_intro ?_)))
      (wand_intro ?_))))))))
  · -- Child thread (`2 ≤ childTid`) at `0x1014` with `x0 = 0` and native `exclMonAt childTid none`
    refine wpStop_congr_pc (by decide : 0x1010#64 + 4#64 = 0x1014#64) ?_
    let rbc0 : MachineRegs := { rb4 with x0 := 0#64, sp := if rb4.x1 == 0#64 then rb4.sp else rb4.x1 }
    let ChildDrop : MtIPropFor Extra :=
      iprop(multiThreaded ∗
            tpidrOwnAt childTid .discard (if (rb4.x0 &&& CLONE_SETTLS) != 0#64 then rb4.x3 else 0#64) ∗
            ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid childTid (fragSigPending 0#64)))
    refine (entails_of_eq (by dsimp only [ChildDrop]; ac_rfl :
      iprop((PShared ∗ ChildOwn) ∗
            (multiThreaded ∗ regsOwnAt childTid rbc0 ∗
             tpidrOwnAt childTid .discard (if (rb4.x0 &&& CLONE_SETTLS) != 0#64 then rb4.x3 else 0#64) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none)) =
      iprop((PShared ∗ ChildOwn ∗ regsOwnAt childTid rbc0 ∗ exclMonAt childTid none) ∗ ChildDrop))).trans ?_
    refine sep_elim_left.trans ?_
    dsimp only [PShared, ChildOwn]
    exact (entails_of_eq (by ac_rfl)).trans (counter_worker_wp L hchild hthreads rfl)
  · -- Parent thread (`mainTid = 1`) at `0x1014`
    refine wpStop_congr_pc (by decide : 0x1010#64 + 4#64 = 0x1014#64) ?_
    let ParentDrop : MtIPropFor Extra :=
      iprop(tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            erasedTrace)
    refine (entails_of_eq (by dsimp only [ParentDrop]; ac_rfl :
      iprop((PShared ∗ ParentOwn) ∗
            (tpidrOwnAt mainTid .discard 0#64 ∗
             ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
             erasedTrace ∗
             ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt mainTid { rb4 with x0 := BitVec.ofNat 64 retTid }) ∨
              (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt mainTid { rb4 with x0 := err })))) =
      iprop((((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt mainTid { rb4 with x0 := BitVec.ofNat 64 retTid }) ∨
              (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt mainTid { rb4 with x0 := err })) ∗
             (PShared ∗ ParentOwn)) ∗ ParentDrop))).trans ?_
    refine sep_elim_left.trans (or_elim_sep_l ?_ ?_)
    · -- Clone succeeded (`2 ≤ retTid < PID_MAX_LIMIT`)
      refine exists_elim_sep_l fun retTid => sep_assoc.mp.trans (pure_elim_sep_l fun hret => ?_)
      dsimp only [PShared, ParentOwn]
      refine (entails_of_eq (by ac_rfl :
        iprop((multiThreaded ∗ regsOwnAt (Extra := Extra) mainTid { rb4 with x0 := BitVec.ofNat 64 retTid }) ∗
              ((erasedTrace ∗ codeWords counterMainAddr counterMainWords ∗
                codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
                L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
                isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1)) ∗
               (exclMonAt mainTid none ∗ counterOsFrags ∗
                codeWords counterFailAddr counterFailWords ∗
                codeWords counterWaitAddr futexLatchWaitWords ∗
                L.permit γl ∗ ghostHalf γp 0 ∗ latchWaiter γd))) =
        iprop((codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
               regsOwnAt mainTid { rb4 with x0 := BitVec.ofNat 64 retTid } ∗ exclMonAt mainTid none ∗
               codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
               L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
               L.permit γl ∗ ghostHalf γp 0 ∗
               codeWords counterWaitAddr futexLatchWaitWords ∗
               isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
               latchWaiter γd ∗ multiThreaded ∗ counterOsFrags) ∗
              codeWords counterFailAddr counterFailWords))).trans ?_
      exact sep_elim_left.trans (counter_parent_ok_wp L hthreads rfl hret hmulti)
    · -- Clone failed (`-EAGAIN` or `-ENOMEM`)
      refine exists_elim_sep_l fun err => sep_assoc.mp.trans (pure_elim_sep_l fun herr => ?_)
      dsimp only [PShared, ParentOwn]
      refine (entails_of_eq (by ac_rfl :
        iprop((singleThread (Extra := Extra) (.own 1) ∗ regsOwnAt mainTid { rb4 with x0 := err }) ∗
              ((erasedTrace ∗ codeWords counterMainAddr counterMainWords ∗
                codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
                L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
                isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1)) ∗
               (exclMonAt mainTid none ∗ counterOsFrags ∗
                codeWords counterFailAddr counterFailWords ∗
                codeWords counterWaitAddr futexLatchWaitWords ∗
                L.permit γl ∗ ghostHalf γp 0 ∗ latchWaiter γd))) =
        iprop((codeWords counterMainAddr counterMainWords ∗ erasedTrace ∗
               regsOwnAt mainTid { rb4 with x0 := err } ∗
               codeWords counterFailAddr counterFailWords ∗
               singleThread (.own 1) ∗ counterOsFrags) ∗
              (codeWords counterAcqAddr L.acquireWords ∗ codeWords counterRelAddr L.releaseWords ∗
               L.isLock lockNs γl counterLockAddr (counterInv γp γc) ∗
               isFutexLatch latchNs γd counterDoneAddr (ghostHalf γc 1) ∗
               exclMonAt mainTid none ∗ codeWords counterWaitAddr futexLatchWaitWords ∗
               L.permit γl ∗ ghostHalf γp 0 ∗ latchWaiter γd)))).trans ?_
      exact sep_elim_left.trans (counter_parent_fail_wp hthreads rfl herr hsingle)

/-! ## 4. Concrete Camera Bundle & Closed End-to-End Adequacy Theorems -/

/-- Concrete `Extra` camera bundle combining all user ghost-state cameras used by the library
    (the LL/SC reservation camera `ExclMonUR` lives natively in Slot 13 of `MtGF`). -/
@[expose, reducible] def ExampleExtra : Nat → Iris.GFunctor :=
  consExtra ExclTokUR <|
  consExtra (OneShotUR Unit) <|
  consExtra (GhostVarUR Nat) <|
  consExtra MonoNatUR <|
  consExtra AuthNatUR <|
  consExtra (AuthSetUR Nat) emptyExtra

/-- Postcondition for the 2-thread shared-counter program:
    - clean normal exit (`signal = none`, empty `stdout`/`stderr`, never OOM/fault/halt);
    - exit code `2` whenever `SYS_clone` spawned the worker, or `11` (`EAGAIN`) when it failed. -/
@[expose] def counterExitSpec (_ms' : MtState) (term : TermOutcome)
    (_tr : List Arm64.Effect) : Prop :=
  ∃ out : ProcessOutcome,
    term = .exited out ∧
    out.signal = none ∧
    out.stdout = [] ∧
    out.stderr = [] ∧
    (out.exitCode = 2#64 ∨ out.exitCode = 11#64)

/-- Outcome-only postcondition for `ProcessPartialRunsTo`. -/
@[expose] def counterOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
  (out.exitCode = 2#64 ∨ out.exitCode = 11#64)

private theorem counterExitSpec_multi (ms' : MtState) (tr' : List Arm64.Effect) :
    counterExitSpec ms' (.exited {
      exitCode := 2#64, signal := none, stdout := [], stderr := [], fs := ms'.shared.fs }) tr' :=
  ⟨_, rfl, rfl, rfl, rfl, Or.inl rfl⟩

private theorem counterExitSpec_single (ms' : MtState) (tr' : List Arm64.Effect) :
    counterExitSpec ms' (.exited {
      exitCode := 11#64, signal := none, stdout := [], stderr := [], fs := ms'.shared.fs }) tr' :=
  ⟨_, rfl, rfl, rfl, rfl, Or.inr rfl⟩

private theorem counterInitFrag_disc {acqWords relWords : List (BitVec 32)}
    (exclFails : List Bool) (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    MtTpidrDiscardOnly (atTid mainTid (counterInitFrag acqWords relWords exclFails)) := by
  rw [mtTpidrDiscardOnly_atTid_iff]
  have hcf := codeFragOfSegs_eq (by decide) (counterCodeSegs_sorted hacq hrel)
  simp only [counterInitFrag, hcf]
  rfl

private theorem counterInitFrag_mon {acqWords relWords : List (BitVec 32)}
    (exclFails : List Bool) (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    MtExclMonUnknownOnly (atTid mainTid (counterInitFrag acqWords relWords exclFails)) := by
  rw [mtExclMonUnknownOnly_atTid_iff, counterInitFrag_exclMon exclFails hacq hrel]
  exact exclMonUnknownOnly_unknown

private theorem counterInitFrag_hwMonRel {acqWords relWords : List (BitVec 32)}
    (exclFails : List Bool) (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    MtHwMonRel .conc (GhostMtState.ofSingle (counterInitState acqWords relWords exclFails))
      (atTid mainTid (counterInitFrag acqWords relWords exclFails)) := by
  have hhw0 := counterInitFrag_hwMon exclFails hacq hrel
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

private theorem counterInitFrag_dit (s0 : Arm64.State) (f : MachineFrag) :
    MtDitRel (GhostMtState.ofSingle s0) (atTid mainTid f) := by
  intro t hne
  exfalso; apply hne
  simp only [atTid]
  split <;> rfl

/-- Rearrange the 4-conjunct adequacy premise into `counter_program_wp`'s precondition. -/
private theorem counter_adequacy_pre_rearrange {Extra : Nat → Iris.GFunctor}
    {acqWords relWords : List (BitVec 32)} (exclFails : List Bool)
    (hacq : acqWords.length ≤ 64) (hrel : relWords.length ≤ 64) :
    iprop(singleThread (Extra := Extra) (.own 1) ∗
          ownMtFrag (atTid mainTid (counterInitFrag acqWords relWords exclFails)) ∗
          erasedTrace ∗ exclMonAt mainTid none) ⊢
      iprop(singleThread (Extra := Extra) (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
            mtCpuLse ∗ regsOwnAt mainTid (MachineRegs.ofState (counterInitState acqWords relWords exclFails)) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries .discard (AsmCore.Process.initFsState {}).entries)) ∗
            ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 counterCellAddr (.own 1) 0#32 ∗
            ptsTo32 counterDoneAddr (.own 1) 0#32 ∗
            codeWords counterMainAddr counterMainWords ∗
            codeWords counterWorkerAddr counterWorkerWords ∗
            codeWords counterFailAddr counterFailWords ∗
            codeWords counterAcqAddr acqWords ∗
            codeWords counterRelAddr relWords ∗
            codeWords counterSigAddr futexLatchSignalWords ∗
            codeWords counterWaitAddr futexLatchWaitWords) := by
  refine (entails_of_eq (by ac_rfl :
    iprop(singleThread (Extra := Extra) (.own 1) ∗
          ownMtFrag (atTid mainTid (counterInitFrag acqWords relWords exclFails)) ∗
          erasedTrace ∗ exclMonAt mainTid none) =
    iprop(singleThread (Extra := Extra) (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
          ownMtFrag (atTid mainTid (counterInitFrag acqWords relWords exclFails))))).trans ?_
  exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (counterInitFrag_unpack exclFails hacq hrel)))

/-- Generic closed adequacy wrapper through
    `MtAdequacyUnified.mt_wpGen_adequacy_outcome_erased_excl` for any `IsLock`. -/
private theorem counter_lock_adequacy {Handle : Type}
    (L : IsLock (Extra := ExampleExtra) Handle)
    (exclFails : List Bool := [])
    (hacq : L.acquireWords.length ≤ 64) (hrel : L.releaseWords.length ≤ 64)
    (halloc : ∀ (N : AtomSep.MtIris.Namespace) (R : MtIPropFor ExampleExtra),
      iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
        |={⊤, ⊤}=> iprop(∃ γ : Handle,
          L.isLock N γ counterLockAddr R ∗ L.permit γ ∗ L.permit γ)) :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem
        (MtState.ofSingle (counterInitState L.acquireWords L.releaseWords exclFails)) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ counterExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  refine mt_wpGen_adequacy_outcome_erased_excl (Extra := ExampleExtra)
    (f0 := atTid mainTid (counterInitFrag L.acquireWords L.releaseWords exclFails))
    rfl (counterInitState_va _ _ exclFails) (counterInitState_sig _ _ _)
    ((mtMachineRelProp_ofSingle_iff _ _).mpr
      ⟨counterInitState_rel exclFails hacq hrel,
       by rw [counterInitFrag_exclMon exclFails hacq hrel]; trivial,
       by rw [counterInitFrag_hwMon exclFails hacq hrel]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩⟩)
    (counterInitFrag_disc exclFails hacq hrel)
    (counterInitFrag_dit _ _) ?_
    (counterInitFrag_mon exclFails hacq hrel)
    (hhw := counterInitFrag_hwMonRel exclFails hacq hrel)
  refine (counter_adequacy_pre_rearrange exclFails hacq hrel).trans ?_
  exact counter_program_wp L (prog := Program.pureMem)
    (rb0 := MachineRegs.ofState (counterInitState L.acquireWords L.releaseWords exclFails))
    rfl halloc counterExitSpec_multi counterExitSpec_single

/-- Generic closed `ProcessPartialRunsTo` wrapper through
    `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl` for any `IsLock`. -/
private theorem counter_lock_partialRunsTo {Handle : Type}
    (L : IsLock (Extra := ExampleExtra) Handle)
    (exclFails : List Bool := [])
    (hacq : L.acquireWords.length ≤ 64) (hrel : L.releaseWords.length ≤ 64)
    (halloc : ∀ (N : AtomSep.MtIris.Namespace) (R : MtIPropFor ExampleExtra),
      iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
            ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
        |={⊤, ⊤}=> iprop(∃ γ : Handle,
          L.isLock N γ counterLockAddr R ∗ L.permit γ ∗ L.permit γ)) :
    ProcessPartialRunsTo Program.pureMem
      (MtState.ofSingle (counterInitState L.acquireWords L.releaseWords exclFails))
      counterOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := ExampleExtra)
    (f0 := atTid mainTid (counterInitFrag L.acquireWords L.releaseWords exclFails))
    rfl (counterInitState_va _ _ exclFails) (counterInitState_sig _ _ _)
    ((mtMachineRelProp_ofSingle_iff _ _).mpr
      ⟨counterInitState_rel exclFails hacq hrel,
       by rw [counterInitFrag_exclMon exclFails hacq hrel]; trivial,
       by rw [counterInitFrag_hwMon exclFails hacq hrel]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩⟩)
    (counterInitFrag_disc exclFails hacq hrel)
    (counterInitFrag_dit _ _) ?_
    (counterInitFrag_mon exclFails hacq hrel)
    (hhw := counterInitFrag_hwMonRel exclFails hacq hrel)
  refine (counter_adequacy_pre_rearrange exclFails hacq hrel).trans ?_
  exact counter_program_wp L (prog := Program.pureMem)
    (rb0 := MachineRegs.ofState (counterInitState L.acquireWords L.releaseWords exclFails))
    rfl halloc
    (fun _ _ => ⟨⟨rfl, rfl, rfl, Or.inl rfl⟩, trivial⟩)
    (fun _ _ => ⟨⟨rfl, rfl, rfl, Or.inr rfl⟩, trivial⟩)

private def lseSpinLockLocal : IsLock (Extra := ExampleExtra) GName where
  isLock := fun N γ l R => iprop(mtCpuLse ∗ isSpinLock N γ l R)
  locked := spinLocked
  permit := fun _ => iprop(emp)
  isLock_persistent := fun _ _ _ _ => inferInstance
  locked_timeless := fun _ => inferInstance
  locked_exclusive := spinLocked_exclusive
  acquireWords := lseSpinLockAcquireWords
  releaseWords := spinLockReleaseWords
  acquire_spec := fun {prog stop tid N E γ l acqPc R rb r} _ halign hsub hx0 => by
    refine Entails.trans ?_ (lseSpinLock_acquire (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine (entails_of_eq (by ac_rfl : _ = iprop((emp ∗ mtCpuLse) ∗ codeWords acqPc lseSpinLockAcquireWords ∗
      isSpinLock N γ l R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spinLocked γ -∗ R -∗
        wpStop prog stop tid E rb.x30)))).trans ?_
    exact sep_mono emp_sep.mp .rfl
  release_spec := fun {m prog stop tid N E γ l relPc R rb r} _ halign hsub hx0 => by
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(mtCpuLse ∗ (codeWords relPc spinLockReleaseWords ∗ isSpinLock N γ l R ∗
        erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spinLocked γ ∗ R ∗
        (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ emp -∗ wpModeStop m prog stop tid E rb.x30))))).trans ?_
    refine sep_elim_right.trans ?_
    refine Entails.trans ?_ (spinLock_release (m := m) (γ := γ) (R := R) (r := r) halign hsub hx0)
    refine sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))
    refine wand_intro (wand_intro ?_)
    refine (sep_mono (sep_mono (forall_elim rb) .rfl) .rfl).trans ?_
    refine (emp_sep.mpr.trans (sep_mono (pure_intro (PreservesCalleeRegs.refl rb)) .rfl)).trans ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(((⌜PreservesCalleeRegs rb rb⌝ -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗ emp -∗
        wpModeStop m prog stop tid E rb.x30) ∗ ⌜PreservesCalleeRegs rb rb⌝) ∗
        regsOwnAt tid rb ∗ exclMonAt tid none))).trans ?_
    refine (sep_mono Iris.BI.wand_elim_left .rfl).trans ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop(((regsOwnAt tid rb -∗ exclMonAt tid none -∗ emp -∗
        wpModeStop m prog stop tid E rb.x30) ∗ regsOwnAt tid rb) ∗ exclMonAt tid none))).trans ?_
    refine (sep_mono Iris.BI.wand_elim_left .rfl).trans ?_
    refine Iris.BI.wand_elim_left.trans ?_
    exact sep_emp.mpr.trans Iris.BI.wand_elim_left

private theorem alloc_lseSpinLock (N : AtomSep.MtIris.Namespace) (R : MtIPropFor ExampleExtra) :
    iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
          ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
      |={⊤, ⊤}=> iprop(∃ γ : GName,
        lseSpinLockLocal.isLock N γ counterLockAddr R ∗
        lseSpinLockLocal.permit γ ∗
        lseSpinLockLocal.permit γ) := by
  refine fupd_exists_step (spinLock_alloc (Extra := ExampleExtra) N ⊤ (l := counterLockAddr) R (by decide))
    (R := iprop(mtCpuLse ∗ ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32))
    (entails_of_eq (by ac_rfl)) fun γ => ?_
  refine Iris.fupd_intro.trans (Iris.fupd_mono ?_)
  dsimp only [lseSpinLockLocal]
  refine (entails_of_eq (by ac_rfl :
    iprop(isSpinLock (Extra := ExampleExtra) N γ counterLockAddr R ∗
          (mtCpuLse ∗ ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32)) =
    iprop((mtCpuLse ∗ isSpinLock (Extra := ExampleExtra) N γ counterLockAddr R) ∗
          ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32))).trans ?_
  refine sep_elim_left.trans ?_
  exact (sep_emp.mpr.trans (sep_mono .rfl sep_emp.mpr)).trans
    (exists_intro (Ψ := fun γ' =>
      iprop((mtCpuLse ∗ isSpinLock (Extra := ExampleExtra) N γ' counterLockAddr R) ∗ emp ∗ emp)) γ)

private theorem alloc_llscSpinLock (N : AtomSep.MtIris.Namespace) (R : MtIPropFor ExampleExtra) :
    iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
          ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
      |={⊤, ⊤}=> iprop(∃ γ : GName,
        (llscSpinLock (Extra := ExampleExtra)).isLock N γ counterLockAddr R ∗
        (llscSpinLock (Extra := ExampleExtra)).permit γ ∗
        (llscSpinLock (Extra := ExampleExtra)).permit γ) := by
  refine sep_elim_right.trans ?_
  refine fupd_exists_step (spinLock_alloc (Extra := ExampleExtra) N ⊤ (l := counterLockAddr) R (by decide))
    (R := ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32)
    (entails_of_eq (by ac_rfl)) fun γ => ?_
  refine Iris.fupd_intro.trans (Iris.fupd_mono ?_)
  simp only [llscSpinLock_isLock, llscSpinLock_permit]
  refine sep_elim_left.trans ?_
  exact (sep_emp.mpr.trans (sep_mono .rfl sep_emp.mpr)).trans
    (exists_intro (Ψ := fun γ' =>
      iprop(isSpinLock (Extra := ExampleExtra) N γ' counterLockAddr R ∗ emp ∗ emp)) γ)

private theorem alloc_ticketLock (N : AtomSep.MtIris.Namespace) (R : MtIPropFor ExampleExtra) :
    iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
          ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
      |={⊤, ⊤}=> iprop(∃ γ : TicketHandle,
        (ticketLock_isLock (Extra := ExampleExtra)).isLock N γ counterLockAddr R ∗
        (ticketLock_isLock (Extra := ExampleExtra)).permit γ ∗
        (ticketLock_isLock (Extra := ExampleExtra)).permit γ) := by
  refine (ticketLock_alloc (Extra := ExampleExtra) N ⊤ (l := counterLockAddr) R (by decide)).trans
    (Iris.fupd_mono (exists_elim fun γ => ?_))
  have hsplit : ticketMaxWaiters = (1 + 1) + (ticketMaxWaiters - 2) := by decide
  rw [hsplit]
  simp only [ticketLock_isLock_isLock, ticketLock_isLock_permit]
  refine (sep_mono .rfl ((ticketPermit_split (Extra := ExampleExtra) γ (1 + 1) (ticketMaxWaiters - 2)).trans
    (sep_elim_left.trans (ticketPermit_split (Extra := ExampleExtra) γ 1 1)))).trans ?_
  exact exists_intro (Ψ := fun γ' =>
    iprop(isTicketLock (Extra := ExampleExtra) N γ' counterLockAddr R ∗
          ticketPermit γ' 1 ∗ ticketPermit γ' 1)) γ

private theorem alloc_futexMutex (N : AtomSep.MtIris.Namespace) (R : MtIPropFor ExampleExtra) :
    iprop(mtCpuLse ∗ ptsTo32 counterLockAddr (.own 1) 0#32 ∗
          ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32 ∗ R) ⊢
      |={⊤, ⊤}=> iprop(∃ γ : GName,
        (futexMutex_isLock (Extra := ExampleExtra)).isLock N γ counterLockAddr R ∗
        (futexMutex_isLock (Extra := ExampleExtra)).permit γ ∗
        (futexMutex_isLock (Extra := ExampleExtra)).permit γ) := by
  refine fupd_exists_step
    (futexMutex_alloc (Extra := ExampleExtra) N ⊤ (l := counterLockAddr) R (by decide) (by decide))
    (R := ptsTo32 (counterLockAddr + 4#64) (.own 1) 0#32)
    (entails_of_eq (by ac_rfl)) fun γ => ?_
  refine Iris.fupd_intro.trans (Iris.fupd_mono ?_)
  simp only [futexMutex_isLock_isLock, futexMutex_isLock_permit]
  refine sep_elim_left.trans ?_
  exact (sep_emp.mpr.trans (sep_mono .rfl sep_emp.mpr)).trans
    (exists_intro (Ψ := fun γ' =>
      iprop(isFutexMutex (Extra := ExampleExtra) N γ' counterLockAddr R ∗ emp ∗ emp)) γ)

/-- **End-to-end adequacy (LSE `CASAL` SpinLock)** via `MtAdequacyUnified`. -/
theorem counter_lseSpinLock_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem
        (MtState.ofSingle (counterInitState lseSpinLockAcquireWords spinLockReleaseWords)) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ counterExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  exact counter_lock_adequacy lseSpinLockLocal []
    (by decide) (by decide) alloc_lseSpinLock

/-- **End-to-end `ProcessPartialRunsTo` (LSE `CASAL` SpinLock)** via `MtAdequacyUnified`. -/
theorem counter_lseSpinLock_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem
      (MtState.ofSingle (counterInitState lseSpinLockAcquireWords spinLockReleaseWords))
      counterOutcomePost (fun _ => False) (fun _ _ => True) := by
  exact counter_lock_partialRunsTo lseSpinLockLocal []
    (by decide) (by decide) alloc_lseSpinLock

/-- **End-to-end adequacy (wraparound-safe LSE `LDADDAL` TicketLock)** via `MtAdequacyUnified`. -/
theorem counter_ticketLock_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem
        (MtState.ofSingle (counterInitState ticketLockAcquireWords ticketLockReleaseWords)) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ counterExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  simpa only [ticketLock_isLock_acquireWords, ticketLock_isLock_releaseWords] using
    counter_lock_adequacy (ticketLock_isLock (Extra := ExampleExtra)) []
      (by simp only [ticketLock_isLock_acquireWords]; decide)
      (by simp only [ticketLock_isLock_releaseWords]; decide)
      alloc_ticketLock

/-- **End-to-end `ProcessPartialRunsTo` (TicketLock)** via `MtAdequacyUnified`. -/
theorem counter_ticketLock_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem
      (MtState.ofSingle (counterInitState ticketLockAcquireWords ticketLockReleaseWords))
      counterOutcomePost (fun _ => False) (fun _ _ => True) := by
  simpa only [ticketLock_isLock_acquireWords, ticketLock_isLock_releaseWords] using
    counter_lock_partialRunsTo (ticketLock_isLock (Extra := ExampleExtra)) []
      (by simp only [ticketLock_isLock_acquireWords]; decide)
      (by simp only [ticketLock_isLock_releaseWords]; decide)
      alloc_ticketLock

/-- **End-to-end adequacy (3-state blocking `FutexMutex`)** via `MtAdequacyUnified`. -/
theorem counter_futexMutex_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem
        (MtState.ofSingle (counterInitState futexMutexAcquireWords futexMutexReleaseWords)) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ counterExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  simpa only [futexMutex_isLock_acquireWords, futexMutex_isLock_releaseWords] using
    counter_lock_adequacy (futexMutex_isLock (Extra := ExampleExtra)) []
      (by simp only [futexMutex_isLock_acquireWords]; decide)
      (by simp only [futexMutex_isLock_releaseWords]; decide)
      alloc_futexMutex

/-- **End-to-end `ProcessPartialRunsTo` (`FutexMutex`)** via `MtAdequacyUnified`. -/
theorem counter_futexMutex_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem
      (MtState.ofSingle (counterInitState futexMutexAcquireWords futexMutexReleaseWords))
      counterOutcomePost (fun _ => False) (fun _ _ => True) := by
  simpa only [futexMutex_isLock_acquireWords, futexMutex_isLock_releaseWords] using
    counter_lock_partialRunsTo (futexMutex_isLock (Extra := ExampleExtra)) []
      (by simp only [futexMutex_isLock_acquireWords]; decide)
      (by simp only [futexMutex_isLock_releaseWords]; decide)
      alloc_futexMutex

/-- **End-to-end adequacy (LL/SC `LDAXR`/`STLXR` SpinLock)** via `MtAdequacyUnified`, for any
    finite spurious-failure oracle stream `exclFails : List Bool`. -/
theorem counter_llscSpinLock_adequacy (exclFails : List Bool := []) :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem
        (MtState.ofSingle
          (counterInitState llscSpinLockAcquireWords spinLockReleaseWords exclFails)) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ counterExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  simpa only [llscSpinLock_acquireWords, llscSpinLock_releaseWords] using
    counter_lock_adequacy (llscSpinLock (Extra := ExampleExtra)) exclFails
      (by simp only [llscSpinLock_acquireWords]; decide)
      (by simp only [llscSpinLock_releaseWords]; decide)
      alloc_llscSpinLock

/-- **End-to-end `ProcessPartialRunsTo` (LL/SC `LDAXR`/`STLXR` SpinLock)** via
    `MtAdequacyUnified`, for any finite spurious-failure oracle stream `exclFails : List Bool`. -/
theorem counter_llscSpinLock_partialRunsTo (exclFails : List Bool := []) :
    ProcessPartialRunsTo Program.pureMem
      (MtState.ofSingle
        (counterInitState llscSpinLockAcquireWords spinLockReleaseWords exclFails))
      counterOutcomePost (fun _ => False) (fun _ _ => True) := by
  simpa only [llscSpinLock_acquireWords, llscSpinLock_releaseWords] using
    counter_lock_partialRunsTo (llscSpinLock (Extra := ExampleExtra)) exclFails
      (by simp only [llscSpinLock_acquireWords]; decide)
      (by simp only [llscSpinLock_releaseWords]; decide)
      alloc_llscSpinLock

/-- Sanity check: `IsLock` protects and returns an arbitrary non-timeless resource `▷ Q`
    (with no `Timeless Q` assumption), because `acquire` strips the invariant's outer `▷` using
    a minted later credit `£ 1`. -/
theorem lock_nonTimeless_payload_acquire {Extra : Nat → Iris.GFunctor}
    {Handle : Type} (L : IsLock (Extra := Extra) Handle)
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : Handle}
    {l acqPc : BitVec 64} (Q : MtIPropFor Extra) {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread) (halign : acqPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords acqPc L.acquireWords ∗ L.isLock N γ l iprop(▷ Q) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗ L.permit γ ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ L.locked γ -∗ ▷ Q -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc :=
  L.acquire_spec hthreads halign hsub hx0

end ProofLib.Arm64.Concurrent.Lib
