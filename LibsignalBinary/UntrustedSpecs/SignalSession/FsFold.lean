/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs
import LibsignalBinary.Proofs.SpecLemmas.FsFold

/-!
# Pure `FsState` Fold Theorems for `Process.initFsState`

**Checked by Lean.** Public theorem facade for `LibsignalBinary.Proofs.SpecLemmas.FsFold`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open Arm64
open CryptoVerification.SignalSession (
  FsTreeWf NoFiles SameFiles dirsFold filesFold stdioPaths
)

theorem FsTreeWf.base : FsTreeWf ({} : FsState).tree :=
  CryptoVerification.SignalSession.FsTreeWf.base

theorem FsTreeWf.setEntry {t : FsTree} (ht : FsTreeWf t) (p : FsPath) (e : Option FsEntry) :
    FsTreeWf (t.setEntry p e) :=
  CryptoVerification.SignalSession.FsTreeWf.setEntry ht p e

theorem FsTreeWf.entries_setEntry {t : FsTree} (ht : FsTreeWf t) (p q : FsPath)
    (e : Option FsEntry) :
    (t.setEntry p e).entries q = if q = p then e else t.entries q :=
  CryptoVerification.SignalSession.FsTreeWf.entries_setEntry ht p q e

theorem FsTreeWf.state_entries_setEntry {a : FsState} (ha : FsTreeWf a.tree) (p q : FsPath)
    (e : Option FsEntry) :
    (a.setEntry p e).entries q = if q = p then e else a.entries q :=
  CryptoVerification.SignalSession.FsTreeWf.state_entries_setEntry ha p q e

theorem FsTreeWf.foldl_dir {a : FsState} (ha : FsTreeWf a.tree) (l : List FsPath) :
    FsTreeWf (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).tree :=
  CryptoVerification.SignalSession.FsTreeWf.foldl_dir ha l

theorem FsTreeWf.dirsFold {a : FsState} (ha : FsTreeWf a.tree) (dirs : List String) :
    FsTreeWf (dirsFold dirs a).tree :=
  CryptoVerification.SignalSession.FsTreeWf.dirsFold ha dirs

theorem FsTreeWf.filesFold {a : FsState} (ha : FsTreeWf a.tree)
    (files : List (String × List (BitVec 8))) :
    FsTreeWf (filesFold files a).tree :=
  CryptoVerification.SignalSession.FsTreeWf.filesFold ha files

theorem FsTreeWf.initFsState (i : Process.ProcessInputs) :
    FsTreeWf (Process.initFsState i).tree :=
  CryptoVerification.SignalSession.FsTreeWf.initFsState i

theorem SameFiles.setEntry {a b : FsState} (ha : FsTreeWf a.tree) (hb : FsTreeWf b.tree)
    (h : SameFiles a b) (p : FsPath) (e : Option FsEntry) :
    SameFiles (a.setEntry p e) (b.setEntry p e) :=
  CryptoVerification.SignalSession.SameFiles.setEntry ha hb h p e

theorem NoFiles.base : NoFiles ({} : FsState) :=
  CryptoVerification.SignalSession.NoFiles.base

theorem initFsState_tree (i : Process.ProcessInputs) :
    (Process.initFsState i).tree = (filesFold i.files (dirsFold i.dirs {})).tree :=
  CryptoVerification.SignalSession.initFsState_tree i

/-- The loaded file system is the files fold over the directories fold. -/
theorem initFsState_entries (i : Process.ProcessInputs) (q : FsPath)
    (hq : q ∉ stdioPaths.map normalizePath) :
    (Process.initFsState i).entries q = (filesFold i.files (dirsFold i.dirs {})).entries q :=
  CryptoVerification.SignalSession.initFsState_entries i q hq

theorem SameFiles.filesFold_same {a b : FsState} (ha : FsTreeWf a.tree) (hb : FsTreeWf b.tree)
    (h : SameFiles a b) (l : List (String × List (BitVec 8))) :
    SameFiles (filesFold l a) (filesFold l b) :=
  CryptoVerification.SignalSession.SameFiles.filesFold_same ha hb h l

end LibsignalBinary.UntrustedSpecs.SignalSession
