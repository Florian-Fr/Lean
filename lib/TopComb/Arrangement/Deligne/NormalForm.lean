module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import TopComb.Arrangement.Deligne.GalleryLattice

/-!
# The normal form of positive galleries

Let `R` be a set with a metric with values in `ℕ` that has local joins and an antipodal map, for
example the set of the regions of a simplicial arrangement of hyperplanes. A list `X₁, …, Xₖ` of
points of `R` gives a class of positive galleries with the starting point `A`: one goes with minimal
galleries from `A` to `X₁`, from `X₁` to `X₂`, and so on. The list is *normal* if consecutive points
are different and if no minimal gallery `Xᵢ₋₁ → Xᵢ` can be continued by a beginning of a minimal
gallery `Xᵢ → Xᵢ₊₁`. Every class of positive galleries has exactly one normal list, the normal form
of F. Garside and P. Deligne. The condition involves only the metric and three consecutive points.

For a finite set `R` the normal form is computed by `normalize`. So the equality of two classes of
positive galleries can be decided. Since every morphism of the groupoid of galleries is a fraction
of positive galleries and the category of positive galleries is embedded in the groupoid, this
solves the word problem of the groupoid.

## Main definitions

* `Gallery.evalList A L`: the class of positive galleries that is given by a list;
* `Gallery.IsNormal A L`: the list `L` is normal;
* `Gallery.normalize A L`: the normal form.

## Main results

* `Gallery.IsNormal.eq_of_evalList_eq`: **normal lists that give the same class are equal**;
* `Gallery.existsUnique_isNormal`: every class of positive galleries has a unique normal list;
* `Gallery.evalList_eq_iff_normalize_eq`: two lists give the same class if and only if they have the
  same normal form.

## References

* F. A. Garside, *The braid group and other groups*, Quart. J. Math. Oxford 20 (1969), 235–254.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.Gallery

variable {R : Type*} [GalleryMetric R] {A X Y Z : R}

/-- The class of the minimal galleries from `A` to `X`, continued by `h`. -/
noncomputable def consGeod (A : R) (h : PosFrom X) : PosFrom A := ⟨h.target, geod A X ≫ h.hom⟩

/-- **The class of positive galleries given by a list of points.** -/
noncomputable def evalList : (A : R) → List R → PosFrom A
  | A, [] => ⟨A, 𝟙 _⟩
  | A, X :: L => consGeod A (evalList X L)

@[simp] theorem evalList_nil : evalList A [] = ⟨A, 𝟙 _⟩ := rfl

@[simp] theorem evalList_cons {L : List R} : evalList A (X :: L) = consGeod A (evalList X L) := rfl

/-- **Normal lists.** Consecutive points are different, and there is no point `Z ≠ X` such that `X`
lies between `A` and `Z` and `Z` lies between `X` and `Y`, for three consecutive points
`A`, `X`, `Y`. -/
def IsNormal : R → List R → Prop
  | _, [] => True
  | A, [X] => A ≠ X
  | A, X :: Y :: L => A ≠ X ∧ (∀ Z, Btw A X Z → Btw X Z Y → Z = X) ∧ IsNormal X (Y :: L)

theorem IsNormal.ne {L : List R} (h : IsNormal A (X :: L)) : A ≠ X := by
  cases L with
  | nil => exact h
  | cons Y L => exact h.1

theorem IsNormal.tail {L : List R} (h : IsNormal A (X :: L)) : IsNormal X L := by
  cases L with
  | nil => trivial
  | cons Y L => exact h.2.2

/-- The point `X` is the greatest end of a minimal beginning of `h`. -/
def IsHead (h : PosFrom A) (X : R) : Prop :=
  ∀ Z, (⟨Z, geod A Z⟩ : PosFrom A) ≤ h ↔ Btw A Z X

theorem btw_antisymm (h : Btw A X Y) (h' : Btw A Y X) : X = Y :=
  congrArg BasedAt.point (le_antisymm (a := (⟨X⟩ : BasedAt A)) (b := ⟨Y⟩) h h')

theorem IsHead.unique {h : PosFrom A} (hX : IsHead h X) (hY : IsHead h Y) : X = Y :=
  btw_antisymm ((hY X).1 ((hX X).2 (.right _ _))) ((hX Y).1 ((hY Y).2 (.right _ _)))

theorem isHead_nil (A : R) : IsHead (⟨A, 𝟙 _⟩ : PosFrom A) A := fun Z => by
  have h := BasedAt.minimal_le_minimal (X := (⟨Z⟩ : BasedAt A)) (Y := ⟨A⟩)
  rwa [BasedAt.minimal, BasedAt.minimal, geod_self] at h

theorem consGeod_mono {h h' : PosFrom X} (hh : h ≤ h') : consGeod A h ≤ consGeod A h' := by
  obtain ⟨u, hu⟩ := hh
  exact ⟨u, (Category.assoc _ _ _).trans (congrArg (geod A X ≫ ·) hu)⟩

theorem consGeod_minimal (h : Btw A X Y) :
    consGeod A (⟨Y, geod X Y⟩ : PosFrom X) = ⟨Y, geod A Y⟩ :=
  congrArg (PosFrom.mk Y) (geod_comp_geod h)

theorem evalList_append_singleton (A E : R) (L : List R) :
    evalList A (L ++ [E]) = (evalList A L).step E := by
  induction L generalizing A with
  | nil => exact congrArg (PosFrom.mk E) ((Category.comp_id _).trans (Category.id_comp _).symm)
  | cons X L ih =>
    rw [List.cons_append, evalList_cons, ih, evalList_cons]
    exact congrArg (PosFrom.mk E) (Category.assoc _ _ _).symm

/-- Every class of positive galleries is given by a list of points. -/
theorem exists_evalList_eq (f : PosFrom A) : ∃ L, evalList A L = f := by
  obtain ⟨D, f⟩ := f
  induction f using hom_induction with
  | id => exact ⟨[], rfl⟩
  | step D E f hD ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L ++ [E], by rw [evalList_append_singleton, hL]; rfl⟩

variable [HasLocalJoins R] [HasAntipode R]

theorem consGeod_le_consGeod {h h' : PosFrom X} : consGeod A h ≤ consGeod A h' ↔ h ≤ h' := by
  refine ⟨fun ⟨(u : pt h.target ⟶ pt h'.target), hu⟩ => ⟨u, ?_⟩, consGeod_mono⟩
  exact cancel_left (g := geod A X) ((Category.assoc _ _ _).symm.trans hu)

theorem consGeod_injective : Function.Injective (consGeod A : PosFrom X → PosFrom A) :=
  fun _ _ h => le_antisymm (consGeod_le_consGeod.1 h.le) (consGeod_le_consGeod.1 h.ge)

/-- **The first step of the normal form.** Among the points `Z` such that `X` lies between `A` and
`Z` and `Z` lies between `X` and `Y` there is a greatest one. -/
theorem existsUnique_greedy (A X Y : R) : ∃! Z, (Btw A X Z ∧ Btw X Z Y) ∧
    ∀ W, Btw A X W → Btw X W Y → Btw A W Z := by
  let h : PosFrom A := consGeod A (⟨Y, geod X Y⟩ : PosFrom X)
  obtain ⟨⟨Z⟩, hZ⟩ := BasedAt.exists_minimal_eq (f := h ⊓ BasedAt.minimal ⊤) inf_le_right
  have key : ∀ W, Btw A X W → ((⟨W, geod A W⟩ : PosFrom A) ≤ h ↔ Btw X W Y) := fun W hW => by
    rw [← consGeod_minimal hW, consGeod_le_consGeod]
    exact BasedAt.minimal_le_minimal (X := (⟨W⟩ : BasedAt X)) (Y := ⟨Y⟩)
  have hle : ∀ W, (⟨W, geod A W⟩ : PosFrom A) ≤ h ↔ Btw A W Z := fun W => by
    refine Iff.trans ?_ (BasedAt.minimal_le_minimal (X := (⟨W⟩ : BasedAt A)) (Y := ⟨Z⟩))
    rw [hZ, le_inf_iff]
    exact (and_iff_left (BasedAt.minimal_le_minimal.2 le_top)).symm
  have hXZ : Btw A X Z := (hle X).1 ((key X (.right _ _)).2 (.left _ _))
  refine ⟨Z, ⟨⟨hXZ, (key Z hXZ).1 ((hle Z).2 (.right _ _))⟩,
    fun W h1 h2 => (hle W).1 ((key W h1).2 h2)⟩, ?_⟩
  rintro Z' ⟨⟨h1, h2⟩, h3⟩
  exact btw_antisymm ((hle Z').1 ((key Z' h1).2 h2))
    (h3 Z hXZ ((key Z hXZ).1 ((hle Z).2 (.right _ _))))

/-- **The greatest minimal beginning depends only on the first two pieces.** -/
theorem IsHead.consGeod {h : PosFrom X} (hY : IsHead h Y) (h1 : Btw A X Z) (h2 : Btw X Z Y)
    (hmax : ∀ W, Btw A X W → Btw X W Y → Btw A W Z) : IsHead (consGeod A h) Z := by
  have hZ : (⟨Z, geod A Z⟩ : PosFrom A) ≤ Gallery.consGeod A h := by
    rw [← consGeod_minimal h1]
    exact consGeod_mono ((hY Z).2 h2)
  have hX : (⟨X, geod A X⟩ : PosFrom A) ≤ Gallery.consGeod A h := ⟨h.hom, rfl⟩
  intro W
  refine ⟨fun hW => ?_, fun hW => le_trans ?_ hZ⟩
  · obtain ⟨⟨V⟩, hV⟩ := BasedAt.exists_minimal_eq (A := A) (X := ⊤)
      (f := (⟨X, geod A X⟩ : PosFrom A) ⊔ ⟨W, geod A W⟩)
      (sup_le (BasedAt.minimal_le_minimal (X := ⟨X⟩) (Y := ⊤) |>.2 le_top)
        (BasedAt.minimal_le_minimal (X := ⟨W⟩) (Y := ⊤) |>.2 le_top))
    have hXV : Btw A X V := BasedAt.minimal_le_minimal (X := (⟨X⟩ : BasedAt A)) (Y := ⟨V⟩) |>.1
      (hV ▸ le_sup_left)
    have hWV : Btw A W V := BasedAt.minimal_le_minimal (X := (⟨W⟩ : BasedAt A)) (Y := ⟨V⟩) |>.1
      (hV ▸ le_sup_right)
    have h3 : (⟨V, geod A V⟩ : PosFrom A) ≤ Gallery.consGeod A h := by
      change BasedAt.minimal (⟨V⟩ : BasedAt A) ≤ _
      rw [hV]
      exact sup_le hX hW
    rw [← consGeod_minimal hXV, consGeod_le_consGeod] at h3
    exact ((hmax V hXV ((hY V).1 h3)).of_left hWV).1
  · exact BasedAt.minimal_le_minimal (X := (⟨W⟩ : BasedAt A)) (Y := ⟨Z⟩) |>.2 hW

/-- The first point of a normal list is the greatest end of a minimal beginning. -/
theorem IsNormal.isHead {L : List R} (h : IsNormal A (X :: L)) :
    IsHead (evalList A (X :: L)) X := by
  induction L generalizing A X with
  | nil =>
    refine (isHead_nil X).consGeod (.right _ _) (.left _ _) fun W _ h2 => ?_
    rw [h2.eq_of_self]
    exact .right _ _
  | cons Y L ih =>
    refine (ih h.2.2).consGeod (.right _ _) (.left _ _) fun W h1 h2 => ?_
    rw [h.2.1 W h1 h2]
    exact .right _ _

/-- **Uniqueness of the normal form.** Normal lists that give the same class of positive galleries
are equal. -/
theorem IsNormal.eq_of_evalList_eq {L L' : List R} (h : IsNormal A L) (h' : IsNormal A L')
    (hL : evalList A L = evalList A L') : L = L' := by
  induction L generalizing A L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons X' L' => exact absurd ((isHead_nil A).unique (by
        have h1 := h'.isHead
        rwa [← hL] at h1)) h'.ne
  | cons X L ih =>
    cases L' with
    | nil => exact absurd ((isHead_nil A).unique (by
        have h1 := h.isHead
        rwa [hL] at h1)) h.ne
    | cons X' L' =>
      obtain rfl : X = X' := h.isHead.unique (by rw [hL]; exact h'.isHead)
      rw [ih h.tail h'.tail (consGeod_injective hL)]

/-! ### Computation of the normal form -/

variable [Fintype R] [DecidableEq R]

instance (A X Y : R) : Decidable (Btw A X Y) := inferInstanceAs (Decidable (_ = _))

/-- The greatest point `Z` such that `X` lies between `A` and `Z` and `Z` lies between `X`
and `Y`. -/
def greedyPoint (A X Y : R) : R :=
  Finset.univ.choose (fun Z => (Btw A X Z ∧ Btw X Z Y) ∧ ∀ W, Btw A X W → Btw X W Y → Btw A W Z)
    ((existsUnique_congr fun _ => by simp).2 (existsUnique_greedy A X Y))

omit [DecidableEq R] in
theorem greedyPoint_spec (A X Y : R) :
    (Btw A X (greedyPoint A X Y) ∧ Btw X (greedyPoint A X Y) Y) ∧
      ∀ W, Btw A X W → Btw X W Y → Btw A W (greedyPoint A X Y) :=
  Finset.choose_property (fun Z => (Btw A X Z ∧ Btw X Z Y) ∧ ∀ W, Btw A X W → Btw X W Y →
    Btw A W Z) Finset.univ _

/-- The normal form of the minimal galleries from `A` to `X`, continued by a normal list. -/
def pushFront : R → R → List R → List R
  | A, X, [] => if A = X then [] else [X]
  | A, X, Y :: L => if A = X then Y :: L else
      greedyPoint A X Y :: pushFront (greedyPoint A X Y) Y L

theorem evalList_pushFront (A X : R) (L : List R) :
    evalList A (pushFront A X L) = consGeod A (evalList X L) := by
  induction L generalizing A X with
  | nil =>
    unfold pushFront
    split_ifs with h
    · subst h
      exact congrArg (PosFrom.mk A) (by rw [geod_self]; exact (Category.id_comp _).symm)
    · rfl
  | cons Y L ih =>
    unfold pushFront
    split_ifs with h
    · subst h
      exact congrArg (PosFrom.mk _) (by rw [geod_self]; exact (Category.id_comp _).symm)
    · have hZ := (greedyPoint_spec A X Y).1
      rw [evalList_cons, ih]
      refine congrArg (PosFrom.mk (evalList Y L).target) ?_
      change geod A _ ≫ geod _ Y ≫ (evalList Y L).hom = geod A X ≫ geod X Y ≫ (evalList Y L).hom
      rw [← geod_comp_geod hZ.1, ← geod_comp_geod hZ.2]
      simp only [Category.assoc]

theorem isNormal_pushFront {L : List R} (h : IsNormal X L) : IsNormal A (pushFront A X L) := by
  induction L generalizing A X with
  | nil =>
    unfold pushFront
    split_ifs with h1
    · trivial
    · exact h1
  | cons Y L ih =>
    have heval := evalList_pushFront A X (Y :: L)
    unfold pushFront at heval ⊢
    split_ifs at heval ⊢ with h1
    · exact h1 ▸ h
    · have hZ := greedyPoint_spec A X Y
      have hne : A ≠ greedyPoint A X Y := by
        intro h2
        have h3 := hZ.1.1
        rw [← h2] at h3
        exact h1 h3.eq_of_self.symm
      have hhead := h.isHead.consGeod hZ.1.1 hZ.1.2 hZ.2
      rw [← heval] at hhead
      have hn := ih (A := greedyPoint A X Y) h.tail
      cases hL : pushFront (greedyPoint A X Y) Y L with
      | nil => exact hne
      | cons Y' L' =>
        rw [hL] at hn hhead
        refine ⟨hne, fun W h2 h3 => btw_antisymm ((hhead W).1 ?_) h2, hn⟩
        rw [← consGeod_minimal h2]
        exact consGeod_mono ((hn.isHead W).2 h3)

/-- **The normal form of a list of points.** -/
def normalize : R → List R → List R
  | _, [] => []
  | A, X :: L => pushFront A X (normalize X L)

@[simp] theorem evalList_normalize (A : R) (L : List R) :
    evalList A (normalize A L) = evalList A L := by
  induction L generalizing A with
  | nil => rfl
  | cons X L ih => rw [normalize, evalList_pushFront, ih, evalList_cons]

theorem isNormal_normalize (A : R) (L : List R) : IsNormal A (normalize A L) := by
  induction L generalizing A with
  | nil => trivial
  | cons X L ih => exact isNormal_pushFront (ih X)

/-- **The word problem for positive galleries.** Two lists of points give the same class of positive
galleries if and only if their normal forms are equal. -/
theorem evalList_eq_iff_normalize_eq {L L' : List R} :
    evalList A L = evalList A L' ↔ normalize A L = normalize A L' :=
  ⟨fun h => (isNormal_normalize A L).eq_of_evalList_eq (isNormal_normalize A L') (by simpa using h),
    fun h => by rw [← evalList_normalize A L, h, evalList_normalize]⟩

instance (A : R) (L L' : List R) : Decidable (evalList A L = evalList A L') :=
  decidable_of_iff _ evalList_eq_iff_normalize_eq.symm

omit [Fintype R] [DecidableEq R] in
/-- **The normal form.** Every class of positive galleries is given by a unique normal list. -/
theorem existsUnique_isNormal [Finite R] (f : PosFrom A) :
    ∃! L, IsNormal A L ∧ evalList A L = f := by
  classical
  have := Fintype.ofFinite R
  obtain ⟨L, rfl⟩ := exists_evalList_eq f
  exact ⟨normalize A L, ⟨isNormal_normalize A L, evalList_normalize A L⟩,
    fun L' h => h.1.eq_of_evalList_eq (isNormal_normalize A L) (by rw [h.2, evalList_normalize])⟩

end TopComb.Gallery
