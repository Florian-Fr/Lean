module

public import TopComb.Cohomology.DoubleCover.SheetCup
public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Trisp.Cells
public import TopComb.Trisp.CohomologyClass
public import TopComb.Trisp.OrbitCovering

/-!
# The powers of `w₁` of a simplicial double cover

Let the group `ℤ₂ = {1, -1}` act on a trisp `S`, let `X` be the space of `S`, and let `A` be a set
of vertices of `S` which contains exactly one element of each orbit of vertices
(`TopComb.GluingData.IsTransversal`). Then the action on `X` is free, and the space of the quotient
trisp `S / ℤ₂` is the orbit space of `X`.

A `k`-simplex of `S` with the vertices `v₀, …, v_k`, in the order of the simplex, is
**multicoloured** if for each `i < k` exactly one of `vᵢ` and `vᵢ₊₁` is an element of `A`
(`TopComb.GluingData.IsMulticoloured`). This property depends only on the orbit of the simplex. The
sum of the cochains dual to the orbits of the multicoloured `k`-simplices is a cocycle of `S / ℤ₂`
with coefficients in the field with two elements, and its class is the power `w₁(X)ᵏ` of the first
Stiefel–Whitney class of the double cover `X → X / ℤ₂`
(`TopComb.GluingData.class_multicolouredCochain`). For `k = 1` this is a description of `w₁(X)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology MulAction SSet
open scoped Simplicial

namespace TopComb

open Height Height.DoubleCover

/-- The product of the successive differences of a sequence of elements of the field with two
elements is `1` if successive elements are different, and `0` otherwise. -/
theorem consecutive_eq_ite (n : ℕ) (a : Fin (n + 2) → F)
    [Decidable (∀ i : Fin (n + 1), a i.succ ≠ a i.castSucc)] :
    consecutive n a = if ∀ i : Fin (n + 1), a i.succ ≠ a i.castSucc then 1 else 0 := by
  classical
  have h2 : ∀ x y : F, x - y = if x ≠ y then 1 else 0 := by decide
  induction n with
  | zero =>
    refine (h2 (a 1) (a 0)).trans (if_congr ?_ rfl rfl)
    exact ⟨fun h i ↦ by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; exact h, fun h ↦ h 0⟩
  | succ n ih =>
    change (a 1 - a 0) * consecutive n (fun i ↦ a i.succ) = _
    have h3 : ∀ p q : Prop, [Decidable p] → [Decidable q] → [Decidable (p ∧ q)] →
        (if p then (1 : F) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
      intro p q _ _ _
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    rw [ih, h2, h3]
    exact if_congr (Fin.forall_fin_succ (P := fun i ↦ a i.succ ≠ a i.castSucc)).symm rfl rfl

/-- The value of a cocycle of the power of `w₁` on a singular simplex with a given lift. -/
theorem cycleValue_cupCycles_of_eq {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction ℤˣ E] {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ) (l : Label E) {n : ℕ}
    {s : (Sing E) _⦋n + 1⦌} {t : (Sing B) _⦋n + 1⦌} (h : (singMap p).app _ s = t) :
    cycleValue (cupCycles (cocycle hp l) n) t =
      consecutive n fun i ↦ l.value (Height.DoubleCover.vertexAt s i) := by
  subst h
  exact cup_value_on_lift hp l n s

/-- Maps of simplicial sets are compatible with the degeneracy maps. -/
theorem app_σ {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) :
    f.app (op ⦋n + 1⦌) (X.σ j x) = Y.σ j (f.app (op ⦋n⦌) x) :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ j).op) x

/-- The product of the differences of the labels along the vertices of a degenerate singular simplex
vanishes. -/
theorem consecutive_vertexAt_σ {X : Type} [TopologicalSpace X] (l : X → F) {n : ℕ}
    (s : (Sing X) _⦋n⦌) (j : Fin (n + 1)) :
    (consecutive n fun i ↦ l (Height.DoubleCover.vertexAt ((Sing X).σ j s) i)) = 0 := by
  classical
  have h : Height.DoubleCover.vertexAt ((Sing X).σ j s) j.succ =
      Height.DoubleCover.vertexAt ((Sing X).σ j s) j.castSucc :=
    (vertexAt_face s (SimplexCategory.σ j) j.succ).trans (Eq.trans
      (congrArg (Height.DoubleCover.vertexAt s)
        ((Fin.predAbove_succ_self j).trans (Fin.predAbove_castSucc_self j).symm))
      (vertexAt_face s (SimplexCategory.σ j) j.castSucc).symm)
  rw [consecutive_eq_ite]
  exact ite_eq_right fun h' ↦ h' j (congrArg l h)

namespace GluingData

variable {S : GluingData.{0}} (ρ : ℤˣ →* End S)

/-- A set `A` of vertices of a trisp with an action of `ℤ₂` which contains **exactly one element of
each orbit** of vertices: a vertex `v` is not in `A` if and only if `-v` is in `A`. -/
def IsTransversal (A : Set (S.Simplex 0)) : Prop :=
  ∀ v : S.Simplex 0, (ρ (-1)).asHom.app _ v ∈ A ↔ v ∉ A

/-- A simplex of a trisp is **multicoloured** with respect to a set `A` of vertices if for each pair
of successive vertices in the order of the simplex exactly one of the two is an element of `A`. -/
def IsMulticoloured (A : Set (S.Simplex 0)) {n : ℕ} (s : S.Simplex n) : Prop :=
  ∀ i : Fin n, vertex s i.succ ∈ A ↔ vertex s i.castSucc ∉ A

variable {ρ} {A : Set (S.Simplex 0)}

/-- An action with a set of vertices which contains exactly one element of each orbit is free on the
vertices. -/
theorem IsTransversal.eq_one (hA : IsTransversal ρ A) (g : ℤˣ) (v : S.Simplex 0)
    (h : (ρ g).asHom.app _ v = v) : g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · have := hA v
    rw [h] at this
    exact absurd this (by tauto)

/-- If an involution of a trisp fixes no vertex, then there is a set of vertices which contains
exactly one element of each orbit. -/
theorem exists_isTransversal (hρ : ∀ v : S.Simplex 0, (ρ (-1)).asHom.app _ v ≠ v) :
    ∃ A : Set (S.Simplex 0), IsTransversal ρ A := by
  let rep (q : (orbitGluing ρ).Simplex 0) : S.Simplex 0 := (orbitsπ_surjective ρ _ q).choose
  have hrep (q : (orbitGluing ρ).Simplex 0) : (orbitsπ ρ).app _ (rep q) = q :=
    (orbitsπ_surjective ρ _ q).choose_spec
  refine ⟨{v | rep ((orbitsπ ρ).app _ v) = v}, fun v ↦ ?_⟩
  have h1 : (orbitsπ ρ).app _ ((ρ (-1)).asHom.app _ v) = (orbitsπ ρ).app _ v :=
    (orbitsπ_eq_iff ρ).2 ⟨-1, rfl⟩
  change rep ((orbitsπ ρ).app _ ((ρ (-1)).asHom.app _ v)) = _ ↔ rep ((orbitsπ ρ).app _ v) ≠ v
  rw [h1]
  refine ⟨fun h h' ↦ hρ v (h.symm.trans h'), fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := (orbitsπ_eq_iff ρ).1 (hrep ((orbitsπ ρ).app _ v))
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one] at hg
    exact absurd hg.symm h
  · exact hg.symm

/-- The map of a trisp to itself given by an element of the group maps multicoloured simplices to
multicoloured simplices. -/
theorem IsTransversal.isMulticoloured_app_iff (hA : IsTransversal ρ A) (g : ℤˣ) {n : ℕ}
    (s : S.Simplex n) : IsMulticoloured A ((ρ g).asHom.app _ s) ↔ IsMulticoloured A s := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one]
    rfl
  · refine forall_congr' fun i ↦ ?_
    rw [app_vertex, app_vertex, hA, hA]
    tauto

variable (ρ A) in
/-- An orbit of simplices is **multicoloured** if its elements are multicoloured. -/
def IsMulticolouredOrbit {n : ℕ} (t : (orbitGluing ρ).Simplex n) : Prop :=
  ∃ s : S.Simplex n, (orbitsπ ρ).app _ s = t ∧ IsMulticoloured A s

/-- The orbit of a simplex is multicoloured if and only if the simplex is multicoloured. -/
theorem IsTransversal.isMulticolouredOrbit_iff (hA : IsTransversal ρ A) {n : ℕ}
    (s : S.Simplex n) :
    IsMulticolouredOrbit ρ A ((orbitsπ ρ).app _ s) ↔ IsMulticoloured A s := by
  refine ⟨fun ⟨s', h, hs'⟩ ↦ ?_, fun h ↦ ⟨s, rfl, h⟩⟩
  obtain ⟨g, rfl⟩ := (orbitsπ_eq_iff ρ).1 h
  exact (hA.isMulticoloured_app_iff g s).1 hs'

open Classical in
variable (ρ A) in
/-- The **multicoloured cochain** `∑ τ_σ` of the quotient trisp, where `σ` runs through
representatives of the orbits of the multicoloured `n`-simplices and `τ_σ` is the cochain dual to
the orbit of `σ`: its value is `1` on the multicoloured orbits and `0` on the other orbits. -/
def multicolouredCochain (n : ℕ) (t : (orbitGluing ρ).Simplex n) : F :=
  if IsMulticolouredOrbit ρ A t then 1 else 0

open Classical in
variable (ρ A) in
/-- If there are only finitely many `n`-simplices, then the multicoloured cochain is the sum of the
cochains dual to the orbits of the multicoloured `n`-simplices. -/
theorem multicolouredCochain_eq_sum (n : ℕ) [Fintype ((orbitGluing ρ).Simplex n)] :
    multicolouredCochain ρ A n =
      ∑ t : (orbitGluing ρ).Simplex n with IsMulticolouredOrbit ρ A t, Pi.single t 1 := by
  funext u
  rw [Finset.sum_apply, Finset.sum_pi_single]
  simp [multicolouredCochain]

variable (ρ) in
/-- The **generator** `τ_σ` of the cochains of the quotient trisp for a simplex `σ`: the cochain
with the value `1` on the orbit of `σ` and the value `0` on the other orbits. -/
def orbitCochain {n : ℕ} (σ : S.Simplex n) : (orbitGluing ρ).Simplex n → F := by
  classical
  exact Pi.single ((orbitsπ ρ).app _ σ) 1

/-- The simplices of an orbit have the same generator. -/
theorem orbitCochain_app (g : ℤˣ) {n : ℕ} (σ : S.Simplex n) :
    orbitCochain ρ ((ρ g).asHom.app _ σ) = orbitCochain ρ σ := by
  have h : (orbitsπ ρ).app _ ((ρ g).asHom.app _ σ) = (orbitsπ ρ).app _ σ :=
    (orbitsπ_eq_iff ρ).2 ⟨g, rfl⟩
  rw [orbitCochain, orbitCochain, h]

/-- **The multicoloured cochain as a sum over representatives.** If `T` is a finite set of
multicoloured `n`-simplices which contains exactly one element of each orbit of multicoloured
`n`-simplices, then the multicoloured cochain is the sum of the generators `τ_σ` for `σ ∈ T`. -/
theorem multicolouredCochain_eq_sum_representatives {n : ℕ} (T : Finset (S.Simplex n))
    (hT : ∀ σ ∈ T, IsMulticoloured A σ)
    (hu : ∀ σ : S.Simplex n, IsMulticoloured A σ →
      ∃! σ' ∈ T, (orbitsπ ρ).app _ σ' = (orbitsπ ρ).app _ σ) :
    multicolouredCochain ρ A n = ∑ σ ∈ T, orbitCochain ρ σ := by
  classical
  funext t
  rw [Finset.sum_apply]
  by_cases ht : IsMulticolouredOrbit ρ A t
  · obtain ⟨σ, rfl, hσ⟩ := ht
    obtain ⟨σ', ⟨h1, h2⟩, h3⟩ := hu σ hσ
    refine (ite_eq_left ⟨σ, rfl, hσ⟩).trans (Eq.symm ?_)
    refine (Finset.sum_eq_single_of_mem σ' h1 fun τ hτ hne ↦ ?_).trans ?_
    · exact Pi.single_eq_of_ne (fun h ↦ hne (h3 τ ⟨hτ, h.symm⟩)) _
    · rw [orbitCochain, h2]
      exact Pi.single_eq_same _ _
  · refine (ite_eq_right ht).trans (Finset.sum_eq_zero fun τ hτ ↦ ?_).symm
    exact Pi.single_eq_of_ne (fun h ↦ ht ⟨τ, h.symm, hT τ hτ⟩) _

/-! ### The labels of the points of the space -/

open Classical in
/-- The labels of the two points in the fibres of the double cover which are given by the set `A`
at the vertices. -/
theorem IsTransversal.exists_label (hA : IsTransversal ρ A) :
    letI := spaceMulAction ρ
    ∃ l : Label S.Space, ∀ v : S.Simplex 0,
      l.value (point v (.single 0)) = if v ∈ A then 0 else 1 := by
  let := spaceMulAction ρ
  let l₀ : Label S.Space := chosenLabel (isQuotientCoveringMap ρ hA.eq_one)
  have hinj (v v' : S.Simplex 0) (h : point v (.single 0) = point v' (.single 0)) : v = v' := by
    have hi : IsInterior (.single 0 : StdSimplex ℝ (Fin (0 + 1))) := fun i ↦ by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp
    simpa using point_injective_of_isInterior hi hi h
  let κ (v : S.Simplex 0) : F := if v ∈ A then 0 else 1
  let f (x : S.Space) : F :=
    if h : ∃ v : S.Simplex 0, point v (.single 0) = x then κ h.choose else l₀.value x
  have hf (v : S.Simplex 0) : f (point v (.single 0)) = κ v := by
    have h : ∃ v' : S.Simplex 0, point v' (.single 0) = point v (.single 0) := ⟨v, rfl⟩
    exact (dite_eq_left h).trans (congrArg κ (hinj _ _ h.choose_spec))
  have hκ (v : S.Simplex 0) : κ ((ρ (-1)).asHom.app _ v) = κ v + 1 := by
    have := hA v
    by_cases hv : v ∈ A
    · simp only [κ, ite_eq_left hv, ite_eq_right (fun h ↦ this.1 h hv), zero_add]
    · simp only [κ, ite_eq_right hv, ite_eq_left (this.2 hv)]
      decide
  refine ⟨⟨f, fun x ↦ ?_⟩, hf⟩
  by_cases hx : ∃ v : S.Simplex 0, point v (.single 0) = x
  · obtain ⟨v, rfl⟩ := hx
    rw [smul_point, hf, hf, hκ]
  · have hx' : ¬ ∃ v : S.Simplex 0, point v (.single 0) = (-1 : ℤˣ) • x := by
      rintro ⟨v, hv⟩
      refine hx ⟨(ρ (-1)).asHom.app _ v, ?_⟩
      rw [← smul_point, hv, smul_smul]
      simp
    have h1 : f x = l₀.value x := dite_eq_right hx
    have h2 : f ((-1 : ℤˣ) • x) = l₀.value ((-1 : ℤˣ) • x) := dite_eq_right hx'
    rw [h1, h2, l₀.flip]

/-! ### The formula -/

/-- The characteristic maps of the simplices of a trisp and of the quotient trisp are compatible. -/
theorem singMap_orbitSpaceMap (ρ : ℤˣ →* End S) {n : ℕ} (s : S.Simplex n) :
    (singMap (orbitSpaceMap ρ)).app (op ⦋n⦌) ((desc S.toSingular).app (op ⦋n⦌) (ofSimplex s)) =
      (desc (orbitGluing ρ).toSingular).app (op ⦋n⦌)
        (ofSimplex (S := orbitGluing ρ) ((orbitsπ ρ).app _ s)) := by
  have h1 := desc_ofSimplex S.toSingular s
  have h2 := desc_ofSimplex (orbitGluing ρ).toSingular ((orbitsπ ρ).app _ s)
  refine (congrArg ((singMap (orbitSpaceMap ρ)).app _) h1).trans (Eq.trans ?_ h2.symm)
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  exact orbitSpaceMap_point ρ s t

/-- The vertices of the characteristic map of a simplex are the points of the vertices of the
simplex. -/
theorem vertexAt_desc_toSingular {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) :
    Height.DoubleCover.vertexAt ((desc S.toSingular).app (op ⦋n⦌) (ofSimplex s)) i =
      point (vertex s i) (.single 0) :=
  (congrArg (Height.DoubleCover.vertexAt · i) (desc_ofSimplex S.toSingular s)).trans
    (point_single s i)

/-- **The powers of `w₁` of a double cover of the space of a trisp.** Let `p : E → |T|` be a
principal double cover of the space of a trisp `T`, with labels of the two points in the fibres, and
choose a lift `L t` of the characteristic map of each `n + 1`-simplex `t`. If `c t` is the product
of the differences of the labels along the vertices of `L t`, then `c` is a cocycle of `T`, and its
class corresponds to `w₁(E)ⁿ⁺¹`. -/
theorem class_of_lifts {T : GluingData.{0}} {E : Type} [TopologicalSpace E] [MulAction ℤˣ E]
    {p : C(E, T.Space)} (hp : IsQuotientCoveringMap p ℤˣ) (l : Label E) (n : ℕ)
    (L : T.Simplex (n + 1) → (Sing E) _⦋n + 1⦌)
    (hL : ∀ t, (singMap p).app _ (L t) = (desc T.toSingular).app (op ⦋n + 1⦌) (ofSimplex t))
    (c : T.Simplex (n + 1) → F)
    (hcL : ∀ t, c t = consecutive n fun i ↦ l.value (Height.DoubleCover.vertexAt (L t) i)) :
    ∃ hc : c ∈ T.cocycles F F (n + 1),
      (T.cohomologyIsoSingular F F (n + 1)).hom (cocycleClass F F ⟨c, hc⟩) = power (w₁ hp) n := by
  let z : (homCochainsSSet F F (TopCat.toSSet.obj T.Space)).cycles (n + 1) :=
    cupCycles (cocycle hp l) n
  have hd : ∀ y ∈ T.toSSet.degenerate (n + 1),
      cocycleValues F F z ((desc T.toSingular).app (op ⦋n + 1⦌) y) = 0 := by
    intro y hy
    rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hy
    obtain ⟨j, y, rfl⟩ := hy
    obtain ⟨x, hx⟩ := simplex_surj hp n ((desc T.toSingular).app (op ⦋n⦌) y)
    have h1 : (desc T.toSingular).app (op ⦋n + 1⦌) (T.toSSet.σ j y) =
        (Sing T.Space).σ j ((desc T.toSingular).app (op ⦋n⦌) y) :=
      app_σ (desc T.toSingular) j y
    have h2 : (singMap p).app _ ((Sing E).σ j x) = (Sing T.Space).σ j ((singMap p).app _ x) :=
      app_σ (singMap p) j x
    exact (cycleValue_cupCycles_of_eq hp l (h2.trans ((congrArg _ hx).trans h1.symm))).trans
      (consecutive_vertexAt_σ l.value x j)
  obtain ⟨hc, h⟩ := cohomologyIsoSingular_cocycleClass z hd
  have hcc : c = fun t ↦ cocycleValues F F z
      ((desc T.toSingular).app (op ⦋n + 1⦌) (ofSimplex t)) := funext fun t ↦
    (hcL t).trans (cycleValue_cupCycles_of_eq hp l (hL t)).symm
  refine ⟨hcc ▸ hc, ?_⟩
  refine (congrArg (fun c ↦ (T.cohomologyIsoSingular F F (n + 1)).hom
    (cocycleClass F F c)) (Subtype.ext hcc)).trans (h.trans ?_)
  rw [← class_eq_w₁ hp l]
  exact cupCycles_class _ _

/-- **The powers of the first Stiefel–Whitney class.** Let `ℤ₂` act on a trisp `S` with space `X`,
and let `A` be a set of vertices which contains exactly one element of each orbit. For `n ≥ 0` the
multicoloured cochain of degree `n + 1` is a cocycle of the quotient trisp, and its class
corresponds to the power `w₁(X)ⁿ⁺¹` under the isomorphism between the cohomology of the quotient
trisp and the singular cohomology of its space. -/
theorem class_multicolouredCochain (hA : IsTransversal ρ A) (n : ℕ) :
    letI := spaceMulAction ρ
    ∃ hc : multicolouredCochain ρ A (n + 1) ∈ (orbitGluing ρ).cocycles F F (n + 1),
      ((orbitGluing ρ).cohomologyIsoSingular F F (n + 1)).hom (cocycleClass F F ⟨_, hc⟩) =
        power (w₁ (isQuotientCoveringMap ρ hA.eq_one)) n := by
  let := spaceMulAction ρ
  have hp := isQuotientCoveringMap ρ hA.eq_one
  obtain ⟨l, hl⟩ := hA.exists_label
  classical
  let rep (t : (orbitGluing ρ).Simplex (n + 1)) : S.Simplex (n + 1) :=
    (orbitsπ_surjective ρ _ t).choose
  have hrep (t : (orbitGluing ρ).Simplex (n + 1)) : (orbitsπ ρ).app _ (rep t) = t :=
    (orbitsπ_surjective ρ _ t).choose_spec
  refine class_of_lifts hp l n (fun t ↦ (desc S.toSingular).app (op ⦋n + 1⦌) (ofSimplex (rep t)))
    (fun t ↦ ?_) _ fun t ↦ ?_
  · refine (singMap_orbitSpaceMap ρ (rep t)).trans ?_
    rw [hrep t]
  · rw [consecutive_eq_ite, multicolouredCochain]
    have h := hA.isMulticolouredOrbit_iff (rep t)
    rw [hrep] at h
    refine if_congr (h.trans (forall_congr' fun i ↦ ?_)) rfl rfl
    have hv := fun i ↦ (congrArg l.value (vertexAt_desc_toSingular (rep t) i)).trans (hl _)
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ Ne (hv i.succ) (hv i.castSucc))).symm
    by_cases h₁ : vertex (rep t) i.succ ∈ A <;>
      by_cases h₂ : vertex (rep t) i.castSucc ∈ A <;> simp [h₁, h₂]

end GluingData

end TopComb
