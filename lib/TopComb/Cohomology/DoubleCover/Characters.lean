module

public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.ModTwo.LocalVanishing
public import TopComb.Cohomology.Singular

@[expose] public section

/-!
# Character classes on products of double covers

Let `pᵢ : Eᵢ → Bᵢ`, `i < k`, be principal double covers, so that `(ℤ/2)^k` acts on `∏ Eᵢ` with
quotient `∏ Bᵢ`, generator `i` acting on factor `i`. A set `χ ⊆ {0, …, k-1}` is a character of
`(ℤ/2)^k`; its class is `charClass hp χ = ∑_{i ∈ χ} prᵢ^* w₁(pᵢ) ∈ H¹(∏ Bᵢ; F₂)`, the
characteristic class of the double cover associated with `χ`.

* `piProj p`: the product projection `∏ Eᵢ → ∏ Bᵢ`; it is open and its fibres are the orbits
  (`eq_of_piProj_eq`).
* `res_charClass_eq_zero`: if `φ : ∏ Eᵢ → ℝ` is continuous and transforms by the character `χ`,
  then `charClass hp χ` restricts to zero on every set over which `φ` has no zero. The sign of `φ`
  is a sheet label of the cover of `χ`, constant along every edge where `φ ≠ 0`.
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory TauCeti Topology Set
open scoped Simplicial
open TopComb.Postnikov (pull)

variable {k : ℕ} {E B : Fin k → Type} [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)]
  [∀ i, MulAction ℤˣ (E i)] {p : ∀ i, C(E i, B i)} (hp : ∀ i, IsQuotientCoveringMap (p i) ℤˣ)

/-- The product projection `∏ Eᵢ → ∏ Bᵢ`. -/
def piProj (p : ∀ i, C(E i, B i)) : C((∀ i, E i), (∀ i, B i)) :=
  ⟨fun x i => p i (x i), continuous_pi fun i => (p i).continuous.comp (continuous_apply i)⟩

omit [∀ i, MulAction ℤˣ (E i)] in
@[simp] theorem piProj_apply (x : ∀ i, E i) (i : Fin k) : piProj p x i = p i (x i) := rfl

/-- The class of the character `χ`: `∑_{i ∈ χ} prᵢ^* w₁(pᵢ)`. -/
def charClass (χ : Finset (Fin k)) : H (∀ i, B i) 1 :=
  ∑ i ∈ χ, pull (ContinuousMap.eval i) R 1 (w₁ (hp i))

include hp in
theorem isOpenMap_piProj : IsOpenMap (piProj p) :=
  IsOpenMap.piMap (fun i => (hp i).isOpenQuotientMap.isOpenMap)
    (Filter.Eventually.of_forall fun i => (hp i).surjective)

include hp in
theorem surjective_piProj : Function.Surjective (piProj p) := fun b =>
  ⟨fun i => ((hp i).surjective (b i)).choose,
    funext fun i => ((hp i).surjective (b i)).choose_spec⟩

/-- The deck transformation of generator `i`. -/
abbrev flip (x : ∀ i, E i) (i : Fin k) : ∀ i, E i := Function.update x i ((-1 : ℤˣ) • x i)

include hp in
/-- The fibres of the product projection are orbits: a quantity invariant under the generators
(on an invariant set) takes the same value on points with the same image. -/
theorem eq_of_piProj_eq {α : Type*} (S : Set (∀ i, E i)) (f : (∀ i, E i) → α)
    (hS : ∀ z i, z ∈ S → flip z i ∈ S) (hf : ∀ z i, z ∈ S → f (flip z i) = f z)
    {x y : ∀ i, E i} (hxy : piProj p x = piProj p y) (hy : y ∈ S) : x ∈ S ∧ f x = f y := by
  classical
  have hor (i : Fin k) : x i = y i ∨ x i = (-1 : ℤˣ) • y i := by
    obtain ⟨g, hg⟩ := (hp i).apply_eq_iff_mem_orbit.mp (congrFun hxy i)
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact .inl ((one_smul _ _).symm.trans hg).symm
    · exact .inr hg.symm
  let z (s : Finset (Fin k)) : ∀ i, E i := fun i => if i ∈ s then x i else y i
  have key : ∀ s, z s ∈ S ∧ f (z s) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa [z] using hy, by simp [z]⟩
    | insert a s ha ih =>
      have hzs : z (insert a s) = Function.update (z s) a (x a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [z]
        · simp [z, hi]
      have hza : z s a = y a := by simp [z, ha]
      rcases hor a with he | he
      · rw [hzs, he, ← hza, Function.update_eq_self]; exact ih
      · rw [hzs, he, ← hza]
        exact ⟨hS _ _ ih.1, (hf _ _ ih.1).trans ih.2⟩
  have hx : z Finset.univ = x := funext fun i => by simp [z]
  simpa [hx] using key Finset.univ

/-- The mod-2 sign label of a real number. -/
def signLabel (r : ℝ) : F := if r < 0 then 1 else 0

theorem signLabel_neg {r : ℝ} (hr : r ≠ 0) : signLabel (-r) = signLabel r + 1 := by
  unfold signLabel
  rcases lt_or_gt_of_ne hr with h | h
  · simp [h, show ¬(-r < 0) by linarith]; decide
  · simp [h.not_gt, show -r < 0 by linarith]

private theorem pull_cohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (z : Z (Sing Y)) :
    pull f R 1 (cl _ z) = cl _ (mapZ (singMap f) z) :=
  map_cl (singMap f) z

private theorem edge_add {X : Type} [TopologicalSpace X] (z w : Z (Sing X)) :
    edge (z + w) = edge z + edge w := by
  unfold edge
  rw [map_add]
  exact (valC _ 1).map_add _ _

private theorem edge_zero {X : Type} [TopologicalSpace X] : edge (0 : Z (Sing X)) = 0 := by
  unfold edge
  rw [map_zero]
  exact (valC _ 1).map_zero

private theorem edge_sum {X : Type} [TopologicalSpace X] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (z : ι → Z (Sing X)) (σ : E₁ X) :
    edge (∑ i ∈ s, z i) σ = ∑ i ∈ s, edge (z i) σ := by
  induction s using Finset.induction_on with
  | empty => simp [edge_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, edge_add, Pi.add_apply, ih]

private theorem compare_maps' {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (p : C(A,B)) (q : C(C,D)) (f : C(A,C)) (g : C(B,D))
    (h : ∀ x, q (f x) = g (p x)) (t : E₁ A) :
    (singMap g).app _ ((singMap p).app _ t) = (singMap q).app _ ((singMap f).app _ t) := by
  apply ((TopCat.of D).toSSetObjEquiv _).injective
  ext v : 1
  exact (h _).symm

include hp in
/-- Singular edges of the base lift to the product of the total spaces, factor by factor. -/
theorem lift_pi_edge (s : E₁ (∀ i, B i)) :
    ∃ t : E₁ (∀ i, E i), (singMap (piProj p)).app _ t = s := by
  choose a ha using fun i => simplex_surj (hp i) 1 ((singMap (ContinuousMap.eval i)).app _ s)
  let t := ((TopCat.of (∀ i, E i)).toSSetObjEquiv _).symm
    (ContinuousMap.pi fun i => (TopCat.of (E i)).toSSetObjEquiv _ (a i))
  refine ⟨t, ((TopCat.of (∀ i, B i)).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  funext i
  exact DFunLike.congr_fun (congrArg ((TopCat.of (B i)).toSSetObjEquiv _) (ha i)) v

/-- **Local vanishing of character classes.** If `φ : ∏ Eᵢ → ℝ` is continuous and changes sign
under generator `i` exactly when `i ∈ χ`, then the class of `χ` restricts to zero on every set
`V ⊆ ∏ Bᵢ` over which `φ` has no zero. -/
theorem res_charClass_eq_zero (χ : Finset (Fin k)) (φ : (∀ i, E i) → ℝ) (hφ : Continuous φ)
    (heq : ∀ x i, φ (Function.update x i ((-1 : ℤˣ) • x i)) = (if i ∈ χ then -1 else 1) * φ x)
    (V : Set (∀ i, B i)) (hV : ∀ x, (fun i => p i (x i)) ∈ V → φ x ≠ 0) :
    res V (charClass hp χ) = 0 := by
  classical
  let l (i : Fin k) := chosenLabel (hp i)
  let S : Set (∀ i, E i) := {x | φ x ≠ 0}
  have hS : ∀ z i, z ∈ S → flip z i ∈ S := by
    intro z i hz
    change φ (flip z i) ≠ 0
    rw [heq]
    exact mul_ne_zero (by split_ifs <;> norm_num) hz
  -- The corrected label `c`, invariant under the generators where `φ ≠ 0`.
  let c (x : ∀ i, E i) : F := signLabel (φ x) + ∑ i ∈ χ, (l i).value (x i)
  have hsum (z : ∀ i, E i) (a : Fin k) : ∑ i ∈ χ, (l i).value (flip z a i) =
      ∑ i ∈ χ, (l i).value (z i) + if a ∈ χ then 1 else 0 := by
    simp only [flip]
    by_cases ha : a ∈ χ
    · rw [← Finset.add_sum_erase χ _ ha, ← Finset.add_sum_erase χ _ ha, ite_eq_left ha,
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      simp only [Function.update_self, (l a).flip]
      abel
    · rw [ite_eq_right ha, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hi))]
  have hc : ∀ z i, z ∈ S → c (flip z i) = c z := by
    intro z a hz
    simp only [c]
    rw [hsum, heq]
    by_cases ha : a ∈ χ
    · rw [ite_eq_left ha, ite_eq_left ha, neg_one_mul, signLabel_neg hz]
      have h2 : (1 : F) + 1 = 0 := by decide
      linear_combination h2
    · rw [ite_eq_right ha, ite_eq_right ha, one_mul, add_zero]
  -- The corrected label descends to the base over the set where `φ ≠ 0`.
  let corr (b : ∀ i, B i) : F := if h : ∃ x, piProj p x = b ∧ φ x ≠ 0 then c h.choose else 0
  have hcorr (x : ∀ i, E i) (hx : φ x ≠ 0) : corr (piProj p x) = c x := by
    have h : ∃ y, piProj p y = piProj p x ∧ φ y ≠ 0 := ⟨x, rfl, hx⟩
    simp only [corr, dite_eq_left h]
    exact (eq_of_piProj_eq hp S c hS hc h.choose_spec.1 hx).2
  -- The cocycle of the character class.
  let z : Z (Sing (∀ i, B i)) :=
    ∑ i ∈ χ, mapZ (singMap (ContinuousMap.eval i)) (cocycle (hp i) (l i))
  have hz : cl _ z = charClass hp χ := by
    simp only [z, charClass, map_sum, ← map_cl]
    rfl
  -- The open set over which `φ` has no zero.
  let W : Set (∀ i, B i) := piProj p '' S
  have hWo : IsOpen W := isOpenMap_piProj hp _ (isOpen_ne_fun hφ continuous_const)
  have hVW : V ⊆ W := by
    intro b hb
    obtain ⟨x, rfl⟩ := surjective_piProj hp b
    exact ⟨x, hV x hb, rfl⟩
  rw [← hz]
  refine local_zero corr fun b hb => ⟨W, hWo, hVW hb, fun s hs => ?_⟩
  obtain ⟨t, rfl⟩ := lift_pi_edge hp s
  -- Every point of the lifted edge lies where `φ ≠ 0`.
  have hpt (v) : φ (path t v) ≠ 0 := by
    obtain ⟨y, hy, hyv⟩ := hs ⟨v, rfl⟩
    have hv : path ((singMap (piProj p)).app _ t) v = piProj p (path t v) :=
      DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app
        (TopCat.ofHom (piProj p)) t) v
    exact (eq_of_piProj_eq hp S (fun _ => ()) hS (fun _ _ _ => rfl)
      (hv ▸ hyv).symm hy).1
  have hf : φ (fst t) ≠ 0 := hpt _
  have hl : φ (lst t) ≠ 0 := hpt _
  -- `φ` has constant sign along the lifted edge.
  have hsign : signLabel (φ (lst t)) = signLabel (φ (fst t)) := by
    have hcont : Continuous fun v => φ (path t v) := hφ.comp (path t).continuous
    unfold signLabel
    by_contra hne
    have hopp : (φ (lst t) < 0 ∧ 0 < φ (fst t)) ∨ (0 < φ (lst t) ∧ φ (fst t) < 0) := by
      rcases lt_or_gt_of_ne hl with h1 | h1 <;> rcases lt_or_gt_of_ne hf with h2 | h2
      · simp [h1, h2] at hne
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
      · simp [h1.not_gt, h2.not_gt] at hne
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨v, hv⟩ := intermediate_value_univ₂ (a := Convexity.StdSimplex.single (1 : Fin 2))
        (b := Convexity.StdSimplex.single (0 : Fin 2)) hcont continuous_const h1.le h2.le
      exact hpt v hv
    · obtain ⟨v, hv⟩ := intermediate_value_univ₂ (a := Convexity.StdSimplex.single (0 : Fin 2))
        (b := Convexity.StdSimplex.single (1 : Fin 2)) hcont continuous_const h2.le h1.le
      exact hpt v hv
  have hi (i : Fin k) :
      edge (mapZ (singMap (ContinuousMap.eval i)) (cocycle (hp i) (l i)))
        ((singMap (piProj p)).app _ t) = (l i).value (lst t i) - (l i).value (fst t i) := by
    rw [edge_map, compare_maps' (piProj p) (p i) (ContinuousMap.eval i) (ContinuousMap.eval i)
      (fun _ => rfl), edge_cocycle, parity_lift, target_map, source_map]
    rfl
  rw [target_map, source_map, hcorr _ hl, hcorr _ hf, edge_sum, Finset.sum_congr rfl
    fun i _ => hi i]
  simp only [c]
  rw [hsign, Finset.sum_sub_distrib]
  ring

end TopComb.Height.DoubleCover
