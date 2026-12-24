module

public import TopComb.SerreGeneralGroups.ProductSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Trivializations over the simplices of the base

Let `π : E → B` be a map of simplicial sets, `Z` a subcomplex of `E` and `(Y, D)` a pair of
simplicial sets. A chart over a `p`-simplex `σ` of `B` (`TopComb.SimplexChart`) is a map
`Δ[p] × Y → E` over `σ` that maps `Δ[p] × D` to `Z`. Let `F^p` be the group of cochains of `(E, Z)`
that vanish on all simplices of `E` over the `(p - 1)`-skeleton of `B`. A cochain `x ∈ F^p` of
degree `p + q` with `d x ∈ F^{p + 1}` has a class in the cohomology `H^q(Y, D)` for every chart over
a `p`-simplex (`TopComb.SimplexChart.valueClass`).

* `TopComb.SimplexChart.valueClass_cobd`: the class of `d x` for a chart over a `(p + 1)`-simplex is
  the alternating sum of the classes of `x` for the faces of the chart;
* `TopComb.SimplexChart.valueClass_eq_zero_of_degenerate`: the class vanishes over degenerate
  simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {B : SSet.{0}} (π : P.right ⟶ B)

/-! ### The filtration by the skeleta of the base -/

/-- The simplices of the subcomplex and the simplices over the simplices of dimension less than `p`
in the base. -/
def stageSub (p : ℕ) : P.right.Subcomplex :=
  (B.skeleton p).preimage π ⊔ pairSub P

variable {π}

theorem mem_stageSub {p n : ℕ} {ρ : P.right _⦋n⦌} : ρ ∈ (stageSub π p).obj (op ⦋n⦌) ↔
    π.app _ ρ ∈ (B.skeleton p).obj (op ⦋n⦌) ∨ ρ ∈ (pairSub P).obj (op ⦋n⦌) := Iff.rfl

theorem stageSub_mono {p p' : ℕ} (h : p ≤ p') : stageSub π p ≤ stageSub π p' :=
  sup_le_sup_right (fun m _ hσ ↦ B.skeleton.monotone h m hσ) _

theorem mem_of_map_epi {S : B.Subcomplex} {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] {σ : B _⦋m⦌}
    (h : B.map f.op σ ∈ S.obj (op ⦋n⦌)) : σ ∈ S.obj (op ⦋m⦌) := by
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi f
  have h₁ := S.map s.section_.op h
  have h₂ : B.map s.section_.op (B.map f.op σ) = σ := by
    rw [← Functor.map_comp_apply, ← op_comp, s.id, op_id, Functor.map_id_apply]
  rwa [← h₂]

theorem yonedaEquiv_symm_app_eq {p n : ℕ} (σ : B _⦋p⦌) (α : (Δ[p] : SSet.{0}) _⦋n⦌) :
    (SSet.yonedaEquiv.symm σ).app _ α = B.map (stdSimplex.objEquiv α).op σ := rfl

theorem epi_of_notMem_boundary {p n : ℕ} {α : (Δ[p] : SSet.{0}) _⦋n⦌}
    (h : α ∉ (boundary p).obj (op ⦋n⦌)) :
    Epi (show ⦋n⦌ ⟶ ⦋p⦌ from stdSimplex.objEquiv α) := by
  rw [SimplexCategory.epi_iff_surjective]
  rw [mem_boundary_iff_notMem_range] at h
  push Not at h
  exact h

theorem notMem_boundary_of_epi {p n : ℕ} (f : ⦋n⦌ ⟶ ⦋p⦌) [Epi f] :
    (stdSimplex.objEquiv.{0}.symm f : (Δ[p] : SSet.{0}) _⦋n⦌) ∉ (boundary p).obj (op ⦋n⦌) := by
  rw [mem_boundary_iff_notMem_range]
  push Not
  exact SimplexCategory.epi_iff_surjective.1 ‹Epi f›

theorem mem_skeleton_of_mem_boundary {p n : ℕ} (σ : B _⦋p⦌) {α : (Δ[p] : SSet.{0}) _⦋n⦌}
    (h : α ∈ (boundary p).obj (op ⦋n⦌)) :
    (SSet.yonedaEquiv.symm σ).app _ α ∈ (B.skeleton p).obj (op ⦋n⦌) := by
  have hα : ¬ Function.Surjective
      (show ⦋n⦌ ⟶ ⦋p⦌ from stdSimplex.objEquiv α).toOrderHom := by
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 h
    exact fun hs ↦ hj (hs j)
  cases p with
  | zero =>
    rw [boundary_zero] at h
    exact h.elim
  | succ p =>
    obtain ⟨j, β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective _ hα
    rw [yonedaEquiv_symm_app_eq]
    have h₁ : B.map (stdSimplex.objEquiv α).op σ = B.map β.op (B.δ j σ) := by
      refine (congrArg (fun f : ⦋n⦌ ⟶ ⦋p + 1⦌ ↦ B.map f.op σ) hβ).trans ?_
      rw [op_comp, Functor.map_comp_apply]
      rfl
    rw [h₁]
    exact (B.skeleton (p + 1)).map β.op (B.mem_skeleton (B.δ j σ) (Nat.lt_succ_self p))

theorem notMem_skeleton_of_epi {p n : ℕ} {σ : B _⦋p⦌} (hσ : σ ∈ B.nonDegenerate p)
    (f : ⦋n⦌ ⟶ ⦋p⦌) [Epi f] : B.map f.op σ ∉ (B.skeleton p).obj (op ⦋n⦌) := fun h ↦
  lt_irrefl p ((B.mem_skeleton_obj_iff_of_nonDegenerate ⟨σ, hσ⟩ p).1 (mem_of_map_epi f h))

/-- A simplex over the `p`-skeleton that does not lie over the `(p - 1)`-skeleton lies over a
non-degenerate `p`-simplex. -/
theorem exists_nonDegenerate_of_mem_skeleton {p n : ℕ} {τ : B _⦋n⦌}
    (h : τ ∈ (B.skeleton (p + 1)).obj (op ⦋n⦌)) (h' : τ ∉ (B.skeleton p).obj (op ⦋n⦌)) :
    ∃ (f : ⦋n⦌ ⟶ ⦋p⦌) (_ : Epi f) (σ : B.nonDegenerate p), τ = B.map f.op σ := by
  obtain ⟨m, f, hf, σ, rfl⟩ := B.exists_nonDegenerate τ
  have hm := (B.mem_skeleton_obj_iff_of_nonDegenerate σ (p + 1)).1 (mem_of_map_epi f h)
  have hm' : ¬ m < p := fun h₁ ↦ h' ((B.skeleton p).map f.op (B.mem_skeleton σ.1 h₁))
  obtain rfl : m = p := by omega
  exact ⟨f, hf, σ, rfl⟩

theorem mem_skeleton_of_degenerate {p : ℕ} {σ : B _⦋p⦌} (h : σ ∈ B.degenerate p) :
    σ ∈ (B.skeleton p).obj (op ⦋p⦌) := by
  obtain ⟨m, hm, f, τ, rfl⟩ := h
  exact (B.skeleton p).map f.op (B.mem_skeleton τ hm)

/-! ### Filtered cochains -/

variable (k π) in
/-- The cochains `x` of degree `n` of the pair in `F^p` with `d x ∈ F^{p + r}`, as functions on the
simplices. -/
def filteredCochains (r p n : ℕ) : Submodule k (P.right _⦋n⦌ → k) where
  carrier := {x | VanishesOn (stageSub π p) x ∧ VanishesOn (stageSub π (p + r)) (simplexCobd _ n x)}
  add_mem' h h' := ⟨h.1.add h'.1, by rw [map_add]; exact h.2.add h'.2⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, by rw [map_zero]; exact fun _ _ ↦ rfl⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [map_smul]; exact h.2.smul a⟩

theorem mem_filteredCochains {r p n : ℕ} {x : P.right _⦋n⦌ → k} : x ∈ filteredCochains k π r p n ↔
    VanishesOn (stageSub π p) x ∧ VanishesOn (stageSub π (p + r)) (simplexCobd _ n x) := Iff.rfl

theorem filteredCochains_anti {r r' p n : ℕ} (h : r ≤ r') :
    filteredCochains k π r' p n ≤ filteredCochains k π r p n := fun _ hx ↦
  ⟨hx.1, hx.2.mono (stageSub_mono (by omega))⟩

theorem simplexCobd_mem_filteredCochains {r p n : ℕ} {x : P.right _⦋n⦌ → k}
    (hx : x ∈ filteredCochains k π r p n) (r' : ℕ) :
    simplexCobd _ n x ∈ filteredCochains k π r' (p + r) (n + 1) :=
  ⟨hx.2, by rw [simplexCobd_simplexCobd]; exact fun _ _ ↦ rfl⟩

/-- An element of `F^{p + 1}` with coboundary in `F^{p + r}` is an element of `F^p`. -/
theorem mem_filteredCochains_of_vanishesOn {r p n : ℕ} {x : P.right _⦋n⦌ → k}
    (hx : VanishesOn (stageSub π (p + r)) x) : x ∈ filteredCochains k π r p n :=
  ⟨hx.mono (stageSub_mono (Nat.le_add_right p r)), hx.cobd⟩

/-! ### Charts -/

variable (π Q) in
/-- A chart over a simplex `σ` of the base: a map `Δ[p] × Y → E` over `σ` that maps `Δ[p] × D` to
the subcomplex of `E`. -/
structure SimplexChart {p : ℕ} (σ : B _⦋p⦌) where
  /-- The map `Δ[p] × Y → E`. -/
  toHom : (Δ[p] ⊗ Q.right : SSet.{0}) ⟶ P.right
  over : ∀ (n : ℕ) (z : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌),
    π.app _ (toHom.app _ z) = (SSet.yonedaEquiv.symm σ).app _ z.1
  mem : ∀ (n : ℕ) (z : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌), z.2 ∈ (pairSub Q).obj (op ⦋n⦌) →
    toHom.app _ z ∈ (pairSub P).obj (op ⦋n⦌)

namespace SimplexChart

variable {p : ℕ} {σ : B _⦋p⦌} (T : SimplexChart Q π σ)

/-- The pullback of a cochain under a chart. -/
def pull {n : ℕ} (x : P.right _⦋n⦌ → k) : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌ → k :=
  x ∘ T.toHom.app (op ⦋n⦌)

theorem pull_cobd {n : ℕ} (x : P.right _⦋n⦌ → k) :
    T.pull (simplexCobd _ n x) = simplexCobd _ n (T.pull x) :=
  (simplexCobd_comp _ _).symm

theorem vanishesOn_pull {n : ℕ} {x : P.right _⦋n⦌ → k} (hx : VanishesOn (stageSub π p) x) :
    VanishesOn (boxSub (pairSub Q) p) (T.pull x) := fun z hz ↦
  hx _ (mem_stageSub.2 ((mem_boxSub.1 hz).imp
    (fun h ↦ by rw [T.over]; exact mem_skeleton_of_mem_boundary σ h) (T.mem n z)))

theorem pull_eq_zero {n : ℕ} {x : P.right _⦋n⦌ → k} (hx : VanishesOn (stageSub π (p + 1)) x) :
    T.pull x = 0 := funext fun z ↦
  hx _ (mem_stageSub.2 (Or.inl (by
    rw [T.over, yonedaEquiv_symm_app_eq]
    exact (B.skeleton (p + 1)).map _ (B.mem_skeleton σ (Nat.lt_succ_self p)))))

theorem pull_eq_zero_of_degenerate (hσ : σ ∈ B.degenerate p) {n : ℕ} {x : P.right _⦋n⦌ → k}
    (hx : VanishesOn (stageSub π p) x) : T.pull x = 0 := funext fun z ↦
  hx _ (mem_stageSub.2 (Or.inl (by
    rw [T.over, yonedaEquiv_symm_app_eq]
    exact (B.skeleton p).map _ (mem_skeleton_of_degenerate hσ))))

/-- The restriction of a chart to a face. -/
def face {p : ℕ} {σ : B _⦋p + 1⦌} (T : SimplexChart Q π σ) (j : Fin (p + 2)) :
    SimplexChart Q π (B.δ j σ) where
  toHom := stdSimplex.δ j ▷ Q.right ≫ T.toHom
  over n z := by
    refine (T.over n ((stdSimplex.δ j ▷ Q.right).app _ z)).trans ?_
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
    rfl
  mem n z hz := T.mem n _ hz

omit [CommRing k] in
theorem pull_face {p : ℕ} {σ : B _⦋p + 1⦌} (T : SimplexChart Q π σ) (j : Fin (p + 2)) {n : ℕ}
    (x : P.right _⦋n⦌ → k) : (T.face j).pull x = faceRestrict j (T.pull x) := rfl

theorem simplexCobd_shuffleValue_pull {q n : ℕ} (h : p + q = n) {x : P.right _⦋n⦌ → k}
    (hx : x ∈ filteredCochains k π 1 p n) :
    simplexCobd _ q (shuffleValue p q n h (T.pull x)) = 0 := by
  have h₁ : simplexCobd _ n (T.pull x) = 0 := by rw [← pull_cobd, T.pull_eq_zero hx.2]
  cases p with
  | zero =>
    obtain rfl : q = n := by omega
    rw [← shuffleValue_cobd_left (zero_add _), h₁, map_zero]
  | succ p =>
    have h₂ := shuffleValue_cobd (q := q) (by omega) (T.pull x)
    rw [h₁, map_zero, Finset.sum_eq_zero fun j _ ↦ by
      rw [(T.vanishesOn_pull hx.1).faceRestrict_box, map_zero, smul_zero], zero_add] at h₂
    have h₃ : IsUnit ((-1 : ℤ) ^ (p + 1)) := (isUnit_one.neg).pow _
    exact (h₃.smul_eq_zero).1 h₂.symm

theorem shuffleValue_pull_mem {q n : ℕ} (h : p + q = n) {x : P.right _⦋n⦌ → k}
    (hx : x ∈ filteredCochains k π 1 p n) :
    shuffleValue p q n h (T.pull x) ∈ relCocycles k Q q :=
  ⟨(T.vanishesOn_pull hx.1).of_box.shuffleValue h, T.simplexCobd_shuffleValue_pull h hx⟩

/-- The class in `H^q(Y, D)` of a cochain `x ∈ F^p` of degree `p + q` with `d x ∈ F^{p + 1}` for a
chart over a `p`-simplex. -/
def valueClass {q n : ℕ} (h : p + q = n) :
    filteredCochains k π 1 p n →ₗ[k] (relCochains k Q).homology q :=
  relClass k Q q ∘ₗ (shuffleValue p q n h ∘ₗ
    LinearMap.funLeft k k (T.toHom.app (op ⦋n⦌))).restrict fun _ hx ↦ T.shuffleValue_pull_mem h hx

theorem valueClass_apply {q n : ℕ} (h : p + q = n) (x : filteredCochains k π 1 p n) :
    T.valueClass h x = relClass k Q q ⟨_, T.shuffleValue_pull_mem h x.2⟩ := rfl

theorem valueClass_eq_zero_iff {q n : ℕ} (h : p + q = n) (x : filteredCochains k π 1 p n) :
    T.valueClass h x = 0 ↔ IsRelCobd (pairSub Q) (shuffleValue p q n h (T.pull x.1)) :=
  relClass_eq_zero_iff _

theorem valueClass_eq_zero_of_vanishesOn {q n : ℕ} (h : p + q = n) (x : filteredCochains k π 1 p n)
    (hx : VanishesOn (stageSub π (p + 1)) x.1) : T.valueClass h x = 0 := by
  rw [valueClass_eq_zero_iff, T.pull_eq_zero hx, map_zero]
  exact isRelCobd_zero _

/-- The class vanishes over degenerate simplices. -/
theorem valueClass_eq_zero_of_degenerate (hσ : σ ∈ B.degenerate p) {q n : ℕ} (h : p + q = n)
    (x : filteredCochains k π 1 p n) : T.valueClass h x = 0 := by
  rw [valueClass_eq_zero_iff, T.pull_eq_zero_of_degenerate hσ x.2.1, map_zero]
  exact isRelCobd_zero _

/-- The coboundary of an element of `F^p` with coboundary in `F^{p + 1}`, as an element of
`F^{p + 1}`. -/
def cobdElt {p n : ℕ} (x : filteredCochains k π 1 p n) : filteredCochains k π 1 (p + 1) (n + 1) :=
  ⟨simplexCobd _ n x.1, simplexCobd_mem_filteredCochains x.2 1⟩

/-- **The class of a coboundary** for a chart over a `(p + 1)`-simplex is the alternating sum of the
classes for the faces of the chart. -/
theorem valueClass_cobd {p : ℕ} {σ : B _⦋p + 1⦌} (T : SimplexChart Q π σ) {q n : ℕ} (h : p + q = n)
    (x : filteredCochains k π 1 p n) : T.valueClass (by omega : p + 1 + q = n + 1) (cobdElt x) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • (T.face j).valueClass h x := by
  simp only [valueClass_apply, ← map_zsmul, ← map_sum]
  rw [relClass_eq_iff]
  have h₁ : shuffleValue (p + 1) q (n + 1) (by omega) (T.pull (simplexCobd _ n x.1)) -
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • shuffleValue p q n h ((T.face j).pull x.1) =
        shuffleValue (p + 1) q (n + 1) (by omega) (simplexCobd _ n (T.pull x.1)) -
          ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
            shuffleValue p q n h (faceRestrict j (T.pull x.1)) := by
    rw [pull_cobd]
    rfl
  have h₂ : VanishesOn ((pairSub Q).preimage (CartesianMonoidalCategory.snd _ _))
      (T.pull x.1) := fun z hz ↦ x.2.1 _ (mem_stageSub.2 (Or.inr (T.mem n z hz)))
  have h₃ : IsRelCobd (pairSub Q) (shuffleValue (p + 1) q (n + 1) (by omega)
      (simplexCobd _ n (T.pull x.1)) - ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
        shuffleValue p q n h (faceRestrict j (T.pull x.1))) := by
    cases q with
    | zero =>
      rw [shuffleValue_cobd_zero, sub_self]
      exact isRelCobd_zero _
    | succ q =>
      rw [shuffleValue_cobd, add_sub_cancel_left]
      refine IsRelCobd.zsmul (n := q + 1) ?_ _
      exact ⟨_, h₂.shuffleValue _, rfl⟩
  rw [← h₁] at h₃
  refine (congrArg (IsRelCobd (pairSub Q)) (congrArg₂ (· - ·) rfl ?_)).mpr h₃
  exact map_sum (relCocycles k Q q).subtype _ _

end SimplexChart

end TopComb
