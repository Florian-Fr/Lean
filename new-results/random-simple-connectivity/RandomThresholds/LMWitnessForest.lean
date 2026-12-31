import RandomThresholds.LMWeakSupply
import RandomThresholds.LeadingForest
open Set
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace RandomThresholds.LMWitnessForest

variable {V : Type*} [Finite V] [DecidableEq V]
variable (S : Set V) (r x : V)

/-- The shadow on internal roles uses only pairs sharing an actual triangle.
    Root pairs need not be excluded from the full triangle family. -/
def interiorShadow (I : Set V) (T : Set (Finset V)) : SimpleGraph I where
  Adj a b := a≠b ∧ ∃ t∈T,a.val∈t ∧ b.val∈t
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp fun _ h => ⟨h.1,h.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure Block where
  roots : Set V
  interior : Set V
  tests : Set (Finset V)
  roots_card : roots.ncard=2
  roots_type : roots⊆S
  interior_type : Disjoint interior S
  roots_poles : r∉roots ∧ x∉roots
  interior_poles : r∉interior ∧ x∉interior
  test_card : ∀ t∈tests,t.card=3
  support : ∀ t∈tests,∀ a∈t,a≠r→a≠x→a∈roots∪interior
  fresh_pole_test : ∃ t∈tests,(↑t:Set V)=insert r roots
  only_fresh_pole : ∀ t∈tests,r∈t→(↑t:Set V)=insert r roots
  other_test : ∀ t∈tests,r∉t→
    (∃ a∈interior,a∈t) ∨ (interior=∅ ∧ (↑t:Set V)=insert x roots)
  interior_connected : ∀ a b : interior,(interiorShadow interior tests).Reachable a b
  root_neighbor : ∀ a∈roots,interior.Nonempty →
    ∃ b∈interior,∃ t∈tests,a∈t ∧ b∈t
  balanced : tests.ncard=2*((roots∪interior).ncard-1)
  strict : ∀ u∈roots,∀ L⊆roots∪interior,u∈L→∀ T⊆tests,
    (∀ t∈T,∀ a∈t,a≠r→a≠x→a∈L) →
    T.ncard≤2*(L.ncard-1) ∧
      (T.ncard=2*(L.ncard-1)→
        (L={u} ∧ T=∅) ∨ (L=roots∪interior ∧ T=tests))

variable {S r x}
def Block.vertices (B : Block S r x) : Set V := B.roots∪B.interior

theorem Block.root_or_interior (B : Block S r x) {a : V}
    (h : a∈B.vertices) (ha : a∉S) : a∈B.interior :=
  h.resolve_left (fun hr => ha (B.roots_type hr))

theorem Block.interior_not_state (B : Block S r x) {a : V} (ha : a∈B.interior) : a∉S :=
  fun hs => Set.disjoint_left.mp B.interior_type ha hs

theorem Block.vertices_no_poles (B : Block S r x) : r∉B.vertices ∧ x∉B.vertices := by
  exact ⟨fun h => h.elim B.roots_poles.1 B.interior_poles.1,
    fun h => h.elim B.roots_poles.2 B.interior_poles.2⟩

/-- Each chronological extension pays at least two distinct sampled faces
    for every newly introduced free label. Equality means either genuinely
    fresh attachment or complete reuse; a partial overlap has integer defect. -/
theorem overlap_step (W : Block S r x) (u : V) (hu : u∈W.roots)
    (L : Set V) (E : Set (Finset V)) (huL : u∈L)
    (hE : ∀ t∈E,∀ a∈t,a≠r→a≠x→a∈L) :
    2*(W.vertices\L).ncard≤(W.tests\E).ncard ∧
      ((W.tests\E).ncard=2*(W.vertices\L).ncard →
        (W.vertices∩L={u} ∧ W.tests∩E=∅) ∨
          (W.vertices⊆L ∧ W.tests⊆E)) := by
  let A := W.vertices∩L
  let T := W.tests∩E
  have ha : u∈A := ⟨Or.inl hu,huL⟩
  have hh := W.strict u hu A inter_subset_left ha T inter_subset_left (fun t ht a ha hr hx =>
    ⟨W.support t ht.1 a ha hr hx,hE t ht.2 a ha hr hx⟩)
  have hA : 1≤A.ncard := by
    simpa using Set.ncard_le_ncard (show {u}⊆A from singleton_subset_iff.mpr ha)
  have hV := Set.ncard_sdiff_add_ncard_of_subset (show A⊆W.vertices from inter_subset_left)
  have hT := Set.ncard_sdiff_add_ncard_of_subset (show T⊆W.tests from inter_subset_left)
  have hVeq : W.vertices\A=W.vertices\L := by
    ext a; simp [A]
  have hTeq : W.tests\T=W.tests\E := by
    ext a; simp [T]
  rw [hVeq] at hV
  rw [hTeq] at hT
  have hb : W.tests.ncard=2*(W.vertices.ncard-1) := W.balanced
  have hAeq : T.ncard≤2*(A.ncard-1) := hh.1
  refine ⟨by omega,fun hEq => ?_⟩
  have hTight : T.ncard=2*(A.ncard-1) := by omega
  rcases hh.2 hTight with h|h
  · exact Or.inl h
  · exact Or.inr ⟨fun a ha => ((show a∈A from h.1.symm ▸ (show a∈W.roots∪W.interior from ha))).2,fun t ht => ((show t∈T from h.2.symm ▸ ht)).2⟩

variable {J : Type*}
def labelUnion (R : Set V) (B : J → Block S r x) : Set V :=
  R∪⋃ j,(B j).vertices

def testUnion (B : J → Block S r x) : Set (Finset V) :=
  ⋃ j,(B j).tests

theorem testUnion_support (R : Set V) (B : J → Block S r x) :
    ∀ t∈testUnion B,∀ a∈t,a≠r→a≠x→a∈labelUnion R B := by
  intro t ht a ha hr hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  exact Or.inr (mem_iUnion.mpr ⟨j,(B j).support t hj a ha hr hx⟩)

/-- If two old blocks have disjoint interiors and different state endpoint
    pairs then their actual triangle-test sets are disjoint. -/
theorem disjoint_tests (B : J → Block S r x)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hi : Function.Injective fun j => (B j).roots) :
    Pairwise (Function.onFun Disjoint fun j => (B j).tests) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t ht ht'
  by_cases hr : r∈t
  · have H := ((B i).only_fresh_pole t ht hr).symm.trans ((B j).only_fresh_pole t ht' hr)
    have H' : (B i).roots=(B j).roots := by
      ext a
      constructor
      · intro ha
        have ha' : a∈insert r (B j).roots := H ▸ Or.inr ha
        exact ha'.resolve_left (fun h => (B i).roots_poles.1 (h ▸ ha))
      · intro ha
        have ha' : a∈insert r (B i).roots := H.symm ▸ Or.inr ha
        exact ha'.resolve_left (fun h => (B j).roots_poles.1 (h ▸ ha))
    exact hij (hi H')
  · rcases (B i).other_test t ht hr with ⟨a,ha,hat⟩|⟨he,htcap⟩
    · have ha' := (B j).root_or_interior
        ((B j).support t ht' a hat (fun h => (B i).interior_poles.1 (h ▸ ha))
          (fun h => (B i).interior_poles.2 (h ▸ ha))) ((B i).interior_not_state ha)
      exact Set.disjoint_left.mp (hd hij) ha ha'
    · rcases (B j).other_test t ht' hr with ⟨a,ha,hat⟩|⟨he',htcap'⟩
      · have H : a∈insert x (B i).roots := htcap ▸ hat
        exact H.elim (fun h => (B j).interior_poles.2 (h ▸ ha))
          (fun h => (B j).interior_not_state ha ((B i).roots_type h))
      · have H := htcap.symm.trans htcap'
        have H' : (B i).roots=(B j).roots := by
          ext a
          constructor
          · intro ha
            have ha' : a∈insert x (B j).roots := H ▸ Or.inr ha
            exact ha'.resolve_left (fun h => (B i).roots_poles.2 (h ▸ ha))
          · intro ha
            have ha' : a∈insert x (B i).roots := H.symm ▸ Or.inr ha
            exact ha'.resolve_left (fun h => (B j).roots_poles.2 (h ▸ ha))
        exact hij (hi H')

theorem insert_pole_cancel {a : V} {A B : Set V} (ha : a∉A) (hb : a∉B)
    (h : insert a A=insert a B) : A=B := by
  ext z
  constructor
  · intro hz
    have H : z∈insert a B := h ▸ (Or.inr hz : z∈insert a A)
    exact H.resolve_left (fun he => ha (he ▸ hz))
  · intro hz
    have H : z∈insert a A := h.symm ▸ (Or.inr hz : z∈insert a B)
    exact H.resolve_left (fun he => hb (he ▸ hz))

theorem interior_unique (B : J → Block S r x)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    {i j : J} {a : V} (hi : a∈(B i).interior) (hj : a∈(B j).interior) : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (hd h) hi hj

theorem interior_test_old (B : J → Block S r x)
    (W : Block S r x) (hT : W.tests⊆testUnion B) {a : V} (ha : a∈W.interior)
    {t : Finset V} (ht : t∈W.tests) (hat : a∈t) :
    ∃ j,t∈(B j).tests ∧ a∈(B j).interior := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hT ht)
  exact ⟨j,hj,(B j).root_or_interior ((B j).support t hj a hat
    (fun h => W.interior_poles.1 (h ▸ ha)) (fun h => W.interior_poles.2 (h ▸ ha)))
    (W.interior_not_state ha)⟩

/-- Full reuse cannot assemble a new witness from multiple old pieces.
    The bare two-triangle disk is allowed and needs separate recognition.
    For nonempty interior, its actual shadow connectivity forces every
    interior role into a single old block, then root contacts force the
    same two state endpoints. -/
theorem full_reuse (B : J → Block S r x)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hi : Function.Injective fun j => (B j).roots)
    (R : Set V) (hRS : R⊆S) (W : Block S r x)
    (hV : W.vertices⊆labelUnion R B) (hT : W.tests⊆testUnion B) :
    ∃ j,W.vertices=(B j).vertices ∧ W.tests=(B j).tests := by
  obtain ⟨tr,htr,htrR⟩ := W.fresh_pole_test
  have htrR' : r∈tr := by change r∈(↑tr:Set V); rw [htrR]; exact mem_insert _ _
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hT htr)
  have hjR : W.roots=(B j).roots := insert_pole_cancel W.roots_poles.1 (B j).roots_poles.1
    (htrR.symm.trans ((B j).only_fresh_pole tr hj htrR'))
  have hInt : W.interior⊆(B j).interior := by
    by_cases hne : W.interior.Nonempty
    · obtain ⟨a,ha⟩ := hne
      have hL := hV (Or.inr ha)
      have hOld := hL.resolve_left (fun hRa => W.interior_not_state ha (hRS hRa))
      obtain ⟨l,hl⟩ := mem_iUnion.mp hOld
      have hal : a∈(B l).interior := (B l).root_or_interior hl (W.interior_not_state ha)
      have hstep : ∀ (u v : W.interior),
          (interiorShadow W.interior W.tests).Adj u v→u.val∈(B l).interior→v.val∈(B l).interior := by
        intro u v huv hu
        obtain ⟨t,ht,hut,hvt⟩ := huv.2
        obtain ⟨k,hkt,hku⟩ := interior_test_old B W hT u.2 ht hut
        have he := interior_unique B hd hu hku
        subst k
        exact (B l).root_or_interior ((B l).support t hkt v.val hvt
          (fun h => W.interior_poles.1 (Eq.mp (congrArg (fun a : V => a∈W.interior) h) v.2)) (fun h => W.interior_poles.2 (Eq.mp (congrArg (fun a : V => a∈W.interior) h) v.2)))
          (W.interior_not_state v.2)
      have hup : ∀ {u v : W.interior}, (interiorShadow W.interior W.tests).Walk u v →
          u.val∈(B l).interior→v.val∈(B l).interior := by
        intro u v p
        induction p with
        | nil => exact id
        | cons h p ih => exact fun hu => ih (hstep _ _ h hu)
      have hlAll : W.interior⊆(B l).interior := by
        intro b hb
        obtain ⟨p⟩ := W.interior_connected ⟨a,ha⟩ ⟨b,hb⟩
        exact hup p hal
      have hlR : W.roots⊆(B l).roots := by
        intro u hu
        obtain ⟨b,hb,t,ht,hut,hbt⟩ := W.root_neighbor u hu ⟨a,ha⟩
        obtain ⟨k,hkt,hkb⟩ := interior_test_old B W hT hb ht hbt
        have he := interior_unique B hd (hlAll hb) hkb
        subst k
        have H := (B l).support t hkt u hut
          (fun h => W.roots_poles.1 (h ▸ hu)) (fun h => W.roots_poles.2 (h ▸ hu))
        exact H.resolve_right (fun h => (B l).interior_not_state h (W.roots_type hu))
      have hlR' : W.roots=(B l).roots :=
        Set.eq_of_subset_of_ncard_le hlR (by rw [W.roots_card,(B l).roots_card])
      have he : l=j := hi (hlR'.symm.trans hjR)
      simpa [he] using hlAll
    · intro a ha
      exact (hne ⟨a,ha⟩).elim
  have hVS : W.vertices⊆(B j).vertices := union_subset_union (hjR.le) hInt
  have hTS : W.tests⊆(B j).tests := by
    intro t ht
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hT ht)
    have hlj : l=j := by
      by_cases hrt : r∈t
      · exact hi ((insert_pole_cancel W.roots_poles.1 (B l).roots_poles.1
          ((W.only_fresh_pole t ht hrt).symm.trans ((B l).only_fresh_pole t hl hrt))).symm.trans hjR)
      · rcases W.other_test t ht hrt with ⟨a,ha,hat⟩|⟨he,htcap⟩
        · have haL := (B l).root_or_interior ((B l).support t hl a hat
            (fun h => W.interior_poles.1 (h ▸ ha)) (fun h => W.interior_poles.2 (h ▸ ha)))
            (W.interior_not_state ha)
          exact interior_unique B hd haL (hInt ha)
        · rcases (B l).other_test t hl hrt with ⟨a,ha,hat⟩|⟨he',htcap'⟩
          · have H : a∈insert x W.roots := htcap ▸ hat
            exact (H.elim (fun h => (B l).interior_poles.2 (h ▸ ha))
              (fun h => (B l).interior_not_state ha (W.roots_type h))).elim
          · exact hi ((insert_pole_cancel W.roots_poles.2 (B l).roots_poles.2
              (htcap.symm.trans htcap')).symm.trans hjR)
    simpa [hlj] using hl
  have hcard : W.roots.Nonempty := by
    have H : W.roots.ncard≠0 := by rw [W.roots_card]; decide
    exact nonempty_iff_ne_empty.mpr (fun he => H (by simp [he]))
  obtain ⟨u,hu⟩ := hcard
  have huj : u∈(B j).roots := hjR ▸ hu
  have hStrict := (B j).strict u huj W.vertices hVS (Or.inl hu) W.tests hTS
    (fun t ht a ha hr hx => W.support t ht a ha hr hx)
  have heq : W.tests.ncard=2*(W.vertices.ncard-1) := W.balanced
  rcases hStrict.2 heq with h|h
  · have hsub : W.roots⊆{u} := fun a ha => h.1 ▸ (Or.inl ha : a∈W.vertices)
    have hle := Set.ncard_le_ncard hsub
    rw [W.roots_card,ncard_singleton] at hle
    omega
  · exact ⟨j,h.1,h.2⟩

theorem leading_step (B : J → Block S r x)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hi : Function.Injective fun j => (B j).roots)
    (R : Set V) (hRS : R⊆S) (W : Block S r x)
    (u : V) (hu : u∈W.roots) (huR : u∈labelUnion R B) :
    2*(W.vertices\labelUnion R B).ncard≤(W.tests\testUnion B).ncard ∧
      ((W.tests\testUnion B).ncard=2*(W.vertices\labelUnion R B).ncard→
        (W.vertices∩labelUnion R B={u} ∧ W.tests∩testUnion B=∅) ∨
          ∃ j,W.vertices=(B j).vertices ∧ W.tests=(B j).tests) := by
  have H := overlap_step W u hu (labelUnion R B) (testUnion B) huR (testUnion_support R B)
  exact ⟨H.1,fun he => (H.2 he).imp id (fun h => full_reuse B hd hi R hRS W h.1 h.2)⟩

end RandomThresholds.LMWitnessForest
