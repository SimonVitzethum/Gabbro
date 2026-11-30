/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Kette.lean
  Subject:   ACCESS CHAINS of the RC11 -> RVWMO lowering. A source ordering path may pass through
             events that neither read nor write (fences, outside events). Such a node is never a
             node of the proof relation: collapse `po ; non-access ; po` by program-order
             transitivity, and collapse a synchronisation with a fence head or tail to the
             ordered-before step between its internal write and read. The resulting chain has
             accesses only, and every step is discharged by rules 4-7/11 or by an external
             reads-from edge. This removes the seq_cst and fence-free premises.
-/
module

public import Core.Katalog.Rows.RiscV.Lowering.Ordnung

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscV

/-- Equality or ordered-before between two source events. -/
def og (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) (a b : E) : Prop :=
  a = b ∨ rvwmoOb H W (ab a) (ab b)

theorem og_refl (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) (a : E) : og H W ab a a :=
  Or.inl rfl

theorem og_ob (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) {a b c : E} (h1 : og H W ab a b) (h2 : rvwmoOb H W (ab b) (ab c)) :
    rvwmoOb H W (ab a) (ab c) := by
  rcases h1 with rfl | h1
  · exact h2
  · exact rvwmoOb_trans h1 h2

theorem og_trans (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) {a b c : E}
    (h1 : og H W ab a b) (h2 : og H W ab b c) : og H W ab a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (rvwmoOb_trans h1 h2)

/-- The core of a synchronisation: the internal write and read are ordered-before, and the source
    endpoints are attached to them by program order (unless the endpoint is the access itself). -/
theorem swPoKern (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : G.sw a b) :
    ∃ p q : E, (G.liest p ∨ G.schreibt p) ∧ (G.liest q ∨ G.schreibt q) ∧
      rvwmoOb H W (ab p) (ab q) ∧
      (a = p ∨ (¬ (G.liest a ∨ G.schreibt a) ∧ G.po a p)) ∧
      (b = q ∨ (¬ (G.liest b ∨ G.schreibt b) ∧ G.po q b)) := by
  obtain ⟨w, x, r, hkopf, hrs, hrf, hat, hrl, hschwanz⟩ := h
  have hwr : rvwmoOb H W (ab w) (ab r) := by
    have hxob := L.rsObOderGleich hk hrs
    have hxr : rvwmoOb H W (ab x) (ab r) := by
      rcases L.rfExternOderPo hrf with hne | hpo
      · exact obVonRfe ⟨(L.einbettung.rf x r).1 hrf, hne⟩
      · exact L.poInOb hpo (Or.inr ((L.wf hk).rf_schreibt x r hrf)) (Or.inl hrl)
    rcases hxob with heq | hob
    · simpa only [heq] using hxr
    · exact rvwmoOb_trans hob hxr
  refine ⟨w, r, ?_, ?_, hwr, ?_, ?_⟩
  · rcases hkopf with ⟨heq, hsa, _⟩ | ⟨_, _, hsw⟩
    · subst a
      exact Or.inr hsa
    · exact Or.inr hsw
  · exact Or.inl hrl
  · rcases hkopf with ⟨heq, _, _⟩ | ⟨hz, hpo, _⟩
    · exact Or.inl heq
    · exact Or.inr ⟨fun ha => (memNichtZaun ha) hz.1, hpo⟩
  · rcases hschwanz with ⟨heq, _, _⟩ | ⟨_, _, hpo, hz⟩
    · exact Or.inl heq.symm
    · exact Or.inr ⟨fun hbacc => (memNichtZaun hbacc) hz.1, hpo⟩

/-- One step of a source ordering path. Every relation the RC11 obligations use (`hb`, `eco`,
    `porf`, `scb`, `psc`) is a path in this step relation. -/
def zkSchritt (G : Graph E Ort Wert) (a b : E) : Prop :=
  G.po a b ∨ G.sw a b ∨ G.rf a b ∨ G.mo a b ∨ G.rb a b

theorem hbInZk {a b : E} (h : G.hb a b) : Relation.TransGen (zkSchritt G) a b := by
  apply transGen_mono (fun x y hxy => ?_) h
  rcases hxy with hpo | hsw
  · exact Or.inl hpo
  · exact Or.inr (Or.inl hsw)

theorem ecoInZk {a b : E} (h : G.eco a b) : Relation.TransGen (zkSchritt G) a b := by
  apply transGen_mono (fun x y hxy => ?_) h
  rcases hxy with hrf | hmo | hrb
  · exact Or.inr (Or.inr (Or.inl hrf))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hmo)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hrb)))

theorem porfInZk {a b : E} (h : G.porf a b) : zkSchritt G a b := by
  rcases h with hpo | hrf
  · exact Or.inl hpo
  · exact Or.inr (Or.inr (Or.inl hrf))

theorem scbInZk {a b : E} (h : G.scb a b) : Relation.TransGen (zkSchritt G) a b := by
  rcases h with hpo | ⟨c, d, hac, _, hcd, hdb, _⟩ | ⟨hhb, _⟩ | hmo | hrb
  · exact Relation.TransGen.single (Or.inl hpo)
  · exact Relation.TransGen.tail
      (Relation.TransGen.trans (Relation.TransGen.single (Or.inl hac)) (hbInZk hcd))
      (Or.inl hdb)
  · exact hbInZk hhb
  · exact Relation.TransGen.single (Or.inr (Or.inr (Or.inr (Or.inl hmo))))
  · exact Relation.TransGen.single (Or.inr (Or.inr (Or.inr (Or.inr hrb))))

theorem pscInZk {a b : E} (h : G.psc a b) : Relation.TransGen (zkSchritt G) a b := by
  rcases h with ⟨c, d, hcd, haEnd, hbEnd⟩ | ⟨hza, hzb, hz⟩
  · have hcd' := scbInZk hcd
    have ha' : a = c ∨ Relation.TransGen (zkSchritt G) a c := by
      rcases haEnd with ⟨hsc, heq⟩ | ⟨hz, hcc⟩
      · subst c
        exact Or.inl rfl
      · rcases hcc with heq | hhb
        · subst c
          exact Or.inl rfl
        · exact Or.inr (hbInZk hhb)
    have hb' : d = b ∨ Relation.TransGen (zkSchritt G) d b := by
      rcases hbEnd with ⟨hsc, heq⟩ | ⟨hz, hcc⟩
      · subst d
        exact Or.inl rfl
      · rcases hcc with heq | hhb
        · subst b
          exact Or.inl rfl
        · exact Or.inr (hbInZk hhb)
    rcases ha' with rfl | ha'
    · rcases hb' with rfl | hb'
      · exact hcd'
      · exact Relation.TransGen.trans hcd' hb'
    · rcases hb' with rfl | hb'
      · exact Relation.TransGen.trans ha' hcd'
      · exact Relation.TransGen.trans ha' (Relation.TransGen.trans hcd' hb')
  · rcases hz with hhb | ⟨c, d, hac, heco, hdb⟩
    · exact hbInZk hhb
    · exact Relation.TransGen.trans (hbInZk hac)
        (Relation.TransGen.trans (ecoInZk heco) (hbInZk hdb))

/-- The state of an access chain. In the second disjunct `c` is the first access on the path and
    `d` the last; they are joined by ordered-before. In the first disjunct no access has been seen
    yet, so both ends are non-accesses joined by program order. -/
def KettenZustand (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) (start z : E) : Prop :=
  (¬ (G.liest start ∨ G.schreibt start) ∧ ¬ (G.liest z ∨ G.schreibt z) ∧ G.po start z) ∨
  ∃ c d : E, (G.liest c ∨ G.schreibt c) ∧ (G.liest d ∨ G.schreibt d) ∧
    (start = c ∨ G.po start c ∨
      ((G.liest start ∨ G.schreibt start) ∧ rvwmoOb H W (ab start) (ab c))) ∧
    (d = z ∨ G.po d z) ∧ og H W ab c d

theorem kettenBasis (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {start z : E} (hs : zkSchritt G start z) : KettenZustand G H W ab start z := by
  have hwf := L.wf hk
  rcases hs with hpo | hsw | hrf | hmo | hrb
  · by_cases hsa : G.liest start ∨ G.schreibt start
    · exact Or.inr ⟨start, start, hsa, hsa, Or.inl rfl, Or.inr hpo, og_refl H W ab start⟩
    · by_cases hza : G.liest z ∨ G.schreibt z
      · exact Or.inr ⟨z, z, hza, hza, Or.inr (Or.inl hpo), Or.inl rfl, og_refl H W ab z⟩
      · exact Or.inl ⟨hsa, hza, hpo⟩
  · obtain ⟨p, q, hp, hq, hpq, hein, haus⟩ := L.swPoKern hk hsw
    have hpre : start = p ∨ G.po start p ∨
        ((G.liest start ∨ G.schreibt start) ∧ rvwmoOb H W (ab start) (ab p)) := by
      rcases hein with heq | he
      · exact Or.inl heq
      · exact Or.inr (Or.inl he.2)
    rcases haus with hzq | hz
    · have hpz : rvwmoOb H W (ab p) (ab z) := by simpa only [← hzq] using hpq
      exact Or.inr ⟨p, z, hp, (by subst z; exact hq), hpre, Or.inl rfl, Or.inr hpz⟩
    · exact Or.inr ⟨p, q, hp, hq, hpre, Or.inr hz.2, Or.inr hpq⟩
  · have hsa : G.liest start ∨ G.schreibt start := Or.inr (hwf.rf_schreibt _ _ hrf)
    have hza : G.liest z ∨ G.schreibt z := Or.inl (hwf.rf_liest _ _ hrf)
    have hob : rvwmoOb H W (ab start) (ab z) := by
      rcases L.rfExternOderPo hrf with hne | hpo
      · exact obVonRfe ⟨(L.einbettung.rf start z).1 hrf, hne⟩
      · exact L.poInOb hpo hsa hza
    exact Or.inr ⟨z, z, hza, hza, Or.inr (Or.inr ⟨hsa, hob⟩), Or.inl rfl, og_refl H W ab z⟩
  · have hm := hwf.mo_schreibt _ _ hmo
    have hsa : G.liest start ∨ G.schreibt start := Or.inr hm.1
    have hza : G.liest z ∨ G.schreibt z := Or.inr hm.2
    have hob : rvwmoOb H W (ab start) (ab z) := obVonMo ((L.einbettung.mo start z).1 hmo)
    exact Or.inr ⟨z, z, hza, hza, Or.inr (Or.inr ⟨hsa, hob⟩), Or.inl rfl, og_refl H W ab z⟩
  · have hrbH := L.einbettung.rb hrb
    rcases hrb with ⟨w', hrf, hmo, hne⟩
    have hsa : G.liest start ∨ G.schreibt start := Or.inl (hwf.rf_liest _ _ hrf)
    have hza : G.liest z ∨ G.schreibt z := Or.inr (hwf.mo_schreibt _ _ hmo).2
    have hob : rvwmoOb H W (ab start) (ab z) := obVonRb hrbH
    exact Or.inr ⟨z, z, hza, hza, Or.inr (Or.inr ⟨hsa, hob⟩), Or.inl rfl, og_refl H W ab z⟩

theorem kettenSchritt (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {start z w : E} (hS : KettenZustand G H W ab start z) (hs : zkSchritt G z w) :
    KettenZustand G H W ab start w := by
  have hwf := L.wf hk
  rcases hS with hS | hS
  · rcases hS with ⟨hnstart, hnz, hpo⟩
    rcases hs with hpozw | hsw | hrf | hmo | hrb
    · by_cases hwacc : G.liest w ∨ G.schreibt w
      · exact Or.inr ⟨w, w, hwacc, hwacc,
          Or.inr (Or.inl (hwf.po_trans _ _ _ hpo hpozw)), Or.inl rfl, og_refl H W ab w⟩
      · exact Or.inl ⟨hnstart, hwacc, hwf.po_trans _ _ _ hpo hpozw⟩
    · obtain ⟨p, q, hp, hq, hpq, hein, haus⟩ := L.swPoKern hk hsw
      have hzp : G.po z p := by
        rcases hein with heq | he
        · exact False.elim (hnz (by subst z; exact hp))
        · exact he.2
      have hpre : start = p ∨ G.po start p ∨
          ((G.liest start ∨ G.schreibt start) ∧ rvwmoOb H W (ab start) (ab p)) :=
        Or.inr (Or.inl (hwf.po_trans _ _ _ hpo hzp))
      rcases haus with hwq | hw
      · have hpw : rvwmoOb H W (ab p) (ab w) := by simpa only [← hwq] using hpq
        exact Or.inr ⟨p, w, hp, (by subst w; exact hq), hpre, Or.inl rfl, Or.inr hpw⟩
      · exact Or.inr ⟨p, q, hp, hq, hpre, Or.inr hw.2, Or.inr hpq⟩
    · exact False.elim (hnz (Or.inr (hwf.rf_schreibt _ _ hrf)))
    · exact False.elim (hnz (Or.inr (hwf.mo_schreibt _ _ hmo).1))
    · rcases hrb with ⟨w', hrf, hmo, hne⟩
      exact False.elim (hnz (Or.inl (hwf.rf_liest _ _ hrf)))
  · rcases hS with ⟨c, d, hc, hd, hpre, hsuf, hcore⟩
    rcases hs with hpozw | hsw | hrf | hmo | hrb
    · by_cases hwacc : G.liest w ∨ G.schreibt w
      · have hdw : G.po d w := by
          rcases hsuf with hdeq | hdz
          · subst d
            exact hpozw
          · exact hwf.po_trans _ _ _ hdz hpozw
        have hodw : rvwmoOb H W (ab d) (ab w) := L.poInOb hdw hd hwacc
        have hcw : og H W ab c w := og_trans H W ab hcore (Or.inr hodw)
        exact Or.inr ⟨c, w, hc, hwacc, hpre, Or.inl rfl, hcw⟩
      · have hdw : G.po d w := by
          rcases hsuf with hdeq | hdz
          · subst d
            exact hpozw
          · exact hwf.po_trans _ _ _ hdz hpozw
        exact Or.inr ⟨c, d, hc, hd, hpre, Or.inr hdw, hcore⟩
    · obtain ⟨p, q, hp, hq, hpq, hein, haus⟩ := L.swPoKern hk hsw
      have hdp : og H W ab d p := by
        rcases hein with hzp | hzp
        · subst z
          rcases hsuf with hdeq | hdpo
          · exact Or.inl hdeq
          · exact Or.inr (L.poInOb hdpo hd hp)
        · rcases hsuf with hdeq | hdpo
          · subst d
            exact Or.inr (L.poInOb hzp.2 hd hp)
          · exact Or.inr (L.poInOb (hwf.po_trans _ _ _ hdpo hzp.2) hd hp)
      have hcq : rvwmoOb H W (ab c) (ab q) := og_ob H W ab (og_trans H W ab hcore hdp) hpq
      rcases haus with hwq | hw
      · have hcw : rvwmoOb H W (ab c) (ab w) := by simpa only [← hwq] using hcq
        exact Or.inr ⟨c, w, hc, (by subst w; exact hq), hpre, Or.inl rfl, Or.inr hcw⟩
      · exact Or.inr ⟨c, q, hc, hq, hpre, Or.inr hw.2, Or.inr hcq⟩
    · have hzacc : G.liest z ∨ G.schreibt z := Or.inr (hwf.rf_schreibt _ _ hrf)
      have hwacc : G.liest w ∨ G.schreibt w := Or.inl (hwf.rf_liest _ _ hrf)
      have hzw : rvwmoOb H W (ab z) (ab w) := by
        rcases L.rfExternOderPo hrf with hne | hpo
        · exact obVonRfe ⟨(L.einbettung.rf z w).1 hrf, hne⟩
        · exact L.poInOb hpo hzacc hwacc
      have hd_w : rvwmoOb H W (ab d) (ab w) := by
        rcases hsuf with hdeq | hdz
        · subst d
          exact hzw
        · exact rvwmoOb_trans (L.poInOb hdz hd hzacc) hzw
      have hcw : og H W ab c w := og_trans H W ab hcore (Or.inr hd_w)
      exact Or.inr ⟨c, w, hc, hwacc, hpre, Or.inl rfl, hcw⟩
    · have hm := hwf.mo_schreibt _ _ hmo
      have hzacc : G.liest z ∨ G.schreibt z := Or.inr hm.1
      have hwacc : G.liest w ∨ G.schreibt w := Or.inr hm.2
      have hzw : rvwmoOb H W (ab z) (ab w) := obVonMo ((L.einbettung.mo z w).1 hmo)
      have hd_w : rvwmoOb H W (ab d) (ab w) := by
        rcases hsuf with hdeq | hdz
        · subst d
          exact hzw
        · exact rvwmoOb_trans (L.poInOb hdz hd hzacc) hzw
      have hcw : og H W ab c w := og_trans H W ab hcore (Or.inr hd_w)
      exact Or.inr ⟨c, w, hc, hwacc, hpre, Or.inl rfl, hcw⟩
    · have hrbH := L.einbettung.rb hrb
      rcases hrb with ⟨w', hrf, hmo, hne⟩
      have hzacc : G.liest z ∨ G.schreibt z := Or.inl (hwf.rf_liest _ _ hrf)
      have hwacc : G.liest w ∨ G.schreibt w := Or.inr (hwf.mo_schreibt _ _ hmo).2
      have hzw : rvwmoOb H W (ab z) (ab w) := obVonRb hrbH
      have hd_w : rvwmoOb H W (ab d) (ab w) := by
        rcases hsuf with hdeq | hdz
        · subst d
          exact hzw
        · exact rvwmoOb_trans (L.poInOb hdz hd hzacc) hzw
      have hcw : og H W ab c w := og_trans H W ab hcore (Or.inr hd_w)
      exact Or.inr ⟨c, w, hc, hwacc, hpre, Or.inl rfl, hcw⟩

theorem kettenZustandVonPfad (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {start z : E} (h : Relation.TransGen (zkSchritt G) start z) : KettenZustand G H W ab start z := by
  induction h with
  | single hs => exact L.kettenBasis hk hs
  | tail hpre hs ih => exact L.kettenSchritt hk ih hs

theorem kettenZustandOb (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {start z : E} (hstart : G.liest start ∨ G.schreibt start)
    (hz : G.liest z ∨ G.schreibt z) (hne : start ≠ z)
    (hS : KettenZustand G H W ab start z) : rvwmoOb H W (ab start) (ab z) := by
  rcases hS with ⟨hns, _, _⟩ | ⟨c, d, hc, hd, hpre, hsuf, hcore⟩
  · exact False.elim (hns hstart)
  · have hoc : og H W ab start c := by
      rcases hpre with heq | hpo | hob
      · exact Or.inl heq
      · exact Or.inr (L.poInOb hpo hstart hc)
      · exact Or.inr hob.2
    have hod : og H W ab d z := by
      rcases hsuf with heq | hpo
      · exact Or.inl heq
      · exact Or.inr (L.poInOb hpo hd hz)
    rcases hoc with rfl | hoc
    · rcases hcore with rfl | hcore
      · rcases hod with rfl | hod
        · exact False.elim (hne rfl)
        · exact hod
      · rcases hod with rfl | hod
        · exact hcore
        · exact rvwmoOb_trans hcore hod
    · rcases hcore with rfl | hcore
      · rcases hod with rfl | hod
        · exact hoc
        · exact rvwmoOb_trans hoc hod
      · rcases hod with rfl | hod
        · exact rvwmoOb_trans hoc hcore
        · exact rvwmoOb_trans (rvwmoOb_trans hoc hcore) hod

theorem kettenZustandZyklusFalsch (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W)
    {start z : E} (hS : KettenZustand G H W ab start z) (hs : zkSchritt G z start) : False := by
  have hwf := L.wf hk
  rcases hS with hS | hS
  · rcases hS with ⟨hnstart, hnz, hpo⟩
    rcases hs with hpo' | hsw | hrf | hmo | hrb
    · exact hwf.po_irrefl start (hwf.po_trans _ _ _ hpo hpo')
    · obtain ⟨p, q, hp, hq, hpq, hein, haus⟩ := L.swPoKern hk hsw
      have hzp : G.po z p := by
        rcases hein with heq | he
        · exact False.elim (hnz (by subst z; exact hp))
        · exact he.2
      have hqs : G.po q start := by
        rcases haus with heq | he
        · exact False.elim (hnstart (by subst start; exact hq))
        · exact he.2
      have hqp : G.po q p := hwf.po_trans _ _ _ hqs (hwf.po_trans _ _ _ hpo hzp)
      exact hk.2.2.1 (ab p) (rvwmoOb_trans hpq (L.poInOb hqp hq hp))
    · exact False.elim (hnz (Or.inr (hwf.rf_schreibt _ _ hrf)))
    · exact False.elim (hnz (Or.inr (hwf.mo_schreibt _ _ hmo).1))
    · rcases hrb with ⟨w', hrf, hmo, hne⟩
      exact False.elim (hnz (Or.inl (hwf.rf_liest _ _ hrf)))
  · rcases hS with ⟨c, d, hc, hd, hpre, hsuf, hcore⟩
    rcases hs with hpo' | hsw | hrf | hmo | hrb
    · by_cases hstartacc : G.liest start ∨ G.schreibt start
      · have hoc : og H W ab start c := by
          rcases hpre with heq | hpo | hob
          · exact Or.inl heq
          · exact Or.inr (L.poInOb hpo hstartacc hc)
          · exact Or.inr hob.2
        have hd_start : rvwmoOb H W (ab d) (ab start) := by
          rcases hsuf with hdeq | hdz
          · subst d
            exact L.poInOb hpo' hd hstartacc
          · exact L.poInOb (hwf.po_trans _ _ _ hdz hpo') hd hstartacc
        exact hk.2.2.1 (ab start) (og_ob H W ab hoc (og_ob H W ab hcore hd_start))
      · have hpc : G.po start c := by
          rcases hpre with heq | hpo | hob
          · exact False.elim (hstartacc (by subst c; exact hc))
          · exact hpo
          · exact False.elim (hstartacc hob.1)
        have hds : G.po d start := by
          rcases hsuf with hdeq | hdz
          · subst d
            exact hpo' 
          · exact hwf.po_trans _ _ _ hdz hpo'
        have hdc : G.po d c := hwf.po_trans _ _ _ hds hpc
        have hodc : rvwmoOb H W (ab d) (ab c) := L.poInOb hdc hd hc
        rcases hcore with rfl | hcore
        · exact hwf.po_irrefl c hdc
        · exact hk.2.2.1 (ab c) (rvwmoOb_trans hcore hodc)
    · obtain ⟨p, q, hp, hq, hpq, hein, haus⟩ := L.swPoKern hk hsw
      have hdp : og H W ab d p := by
        rcases hein with hzp | hzp
        · subst z
          rcases hsuf with hdeq | hdpo
          · exact Or.inl hdeq
          · exact Or.inr (L.poInOb hdpo hd hp)
        · rcases hsuf with hdeq | hdpo
          · subst d
            exact Or.inr (L.poInOb hzp.2 hd hp)
          · exact Or.inr (L.poInOb (hwf.po_trans _ _ _ hdpo hzp.2) hd hp)
      have hcp : og H W ab c p := og_trans H W ab hcore hdp
      have hcq : rvwmoOb H W (ab c) (ab q) := og_ob H W ab hcp hpq
      rcases haus with hsq | hs
      · subst start
        have hoc : og H W ab q c := by
          rcases hpre with heq | hpo | hob
          · exact Or.inl heq
          · exact Or.inr (L.poInOb hpo hq hc)
          · exact Or.inr hob.2
        exact hk.2.2.1 (ab q) (og_ob H W ab hoc hcq)
      · have hnstart : ¬ (G.liest start ∨ G.schreibt start) := hs.1
        have hqstart : G.po q start := hs.2
        have hsc : G.po start c := by
          rcases hpre with heq | hpo | hob
          · exact False.elim (hnstart (by subst c; exact hc))
          · exact hpo
          · exact False.elim (hnstart hob.1)
        have hqc : G.po q c := hwf.po_trans _ _ _ hqstart hsc
        have hoqc : rvwmoOb H W (ab q) (ab c) := L.poInOb hqc hq hc
        have hoqp : rvwmoOb H W (ab q) (ab p) := by
          rcases hcp with rfl | hcp
          · exact hoqc
          · exact rvwmoOb_trans hoqc hcp
        exact hk.2.2.1 (ab p) (rvwmoOb_trans hpq hoqp)
    · have hzacc : G.liest z ∨ G.schreibt z := Or.inr (hwf.rf_schreibt _ _ hrf)
      have hstartacc : G.liest start ∨ G.schreibt start := Or.inl (hwf.rf_liest _ _ hrf)
      have hzw : rvwmoOb H W (ab z) (ab start) := by
        rcases L.rfExternOderPo hrf with hne | hpo
        · exact obVonRfe ⟨(L.einbettung.rf z start).1 hrf, hne⟩
        · exact L.poInOb hpo hzacc hstartacc
      have hoc : og H W ab start c := by
        rcases hpre with heq | hpo | hob
        · exact Or.inl heq
        · exact Or.inr (L.poInOb hpo hstartacc hc)
        · exact Or.inr hob.2
      have hd_z : og H W ab d z := by
        rcases hsuf with hdeq | hdz
        · subst d
          exact og_refl H W ab z
        · exact Or.inr (L.poInOb hdz hd hzacc)
      have hd_start : rvwmoOb H W (ab d) (ab start) := og_ob H W ab hd_z hzw
      exact hk.2.2.1 (ab start) (og_ob H W ab hoc (og_ob H W ab hcore hd_start))
    · have hm := hwf.mo_schreibt _ _ hmo
      have hzacc : G.liest z ∨ G.schreibt z := Or.inr hm.1
      have hstartacc : G.liest start ∨ G.schreibt start := Or.inr hm.2
      have hzw : rvwmoOb H W (ab z) (ab start) := obVonMo ((L.einbettung.mo z start).1 hmo)
      have hoc : og H W ab start c := by
        rcases hpre with heq | hpo | hob
        · exact Or.inl heq
        · exact Or.inr (L.poInOb hpo hstartacc hc)
        · exact Or.inr hob.2
      have hd_z : og H W ab d z := by
        rcases hsuf with hdeq | hdz
        · subst d
          exact og_refl H W ab z
        · exact Or.inr (L.poInOb hdz hd hzacc)
      have hd_start : rvwmoOb H W (ab d) (ab start) := og_ob H W ab hd_z hzw
      exact hk.2.2.1 (ab start) (og_ob H W ab hoc (og_ob H W ab hcore hd_start))
    · have hrbH := L.einbettung.rb hrb
      rcases hrb with ⟨w', hrf, hmo, hne⟩
      have hzacc : G.liest z ∨ G.schreibt z := Or.inl (hwf.rf_liest _ _ hrf)
      have hstartacc : G.liest start ∨ G.schreibt start := Or.inr (hwf.mo_schreibt _ _ hmo).2
      have hzw : rvwmoOb H W (ab z) (ab start) := obVonRb hrbH
      have hoc : og H W ab start c := by
        rcases hpre with heq | hpo | hob
        · exact Or.inl heq
        · exact Or.inr (L.poInOb hpo hstartacc hc)
        · exact Or.inr hob.2
      have hd_z : og H W ab d z := by
        rcases hsuf with hdeq | hdz
        · subst d
          exact og_refl H W ab z
        · exact Or.inr (L.poInOb hdz hd hzacc)
      have hd_start : rvwmoOb H W (ab d) (ab start) := og_ob H W ab hd_z hzw
      exact hk.2.2.1 (ab start) (og_ob H W ab hoc (og_ob H W ab hcore hd_start))

theorem zkAzyklisch (L : LowerRiscV G H W ab) (hk : RvwmoKonsistent H W) : Azyklisch (zkSchritt G) := by
  intro a ha
  cases ha with
  | single hs => exact L.kettenZustandZyklusFalsch hk (L.kettenBasis hk hs) hs
  | tail hpre hs => exact L.kettenZustandZyklusFalsch hk (L.kettenZustandVonPfad hk hpre) hs

end LowerRiscV

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
