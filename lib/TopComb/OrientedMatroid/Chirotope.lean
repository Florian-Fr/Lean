module

public import TopComb.OrientedMatroid.DualPair
public import TopComb.OrientedMatroid.UnderlyingMatroid
public import Mathlib.LinearAlgebra.Determinant

/-!
# Chirotopes

A *chirotope* of rank `r` on a finite set `E` is an alternating map `χ` from the `r`-tuples in `E`
to the signs that is not zero and satisfies a combinatorial form of the Grassmann–Plücker relations:
if `χ x * χ y ≠ 0`, then for every `j` there is an `i` such that the exchange of `x j` and `y i`
does not change this product.

A chirotope defines an oriented matroid (`Chirotope.toOrientedMatroid`).

* Its cocircuits are the sign vectors `e ↦ ± χ (x₁, …, e, …, x_r)`, with `e` at one place, that are
  not zero (`Chirotope.cocircuits_toOrientedMatroid`).
* Its circuits are given by a tuple `x` with `χ x ≠ 0` and `f ∉ {x₁, …, x_r}`: up to sign the value
  is `χ x` at `f` and `-χ (x₁, …, f, …, x_r)`, with `f` at the place `i`, at `x i`
  (`Chirotope.circuits_toOrientedMatroid`).
* The bases of the underlying matroid are the sets `{x₁, …, x_r}` with `χ x ≠ 0`
  (`Chirotope.isBase_toMatroid_iff`), and the rank is `r` (`Chirotope.rank_toOrientedMatroid`).

For vectors `v e` that span a space of dimension `r` over an ordered field, the signs of the
determinants form a chirotope (`Chirotope.ofVectors`), and its oriented matroid is that of the
configuration (`Chirotope.toOrientedMatroid_ofVectors`).

## References

* J. Lawrence, *Oriented matroids and multiply ordered sets*, Linear Algebra Appl. 48 (1982), 1–12.
* L. Gutierrez Novoa, *On n-ordered sets and order completeness*, Pacific J. Math. 15 (1965),
  1337–1345.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

open SignVector Function

variable {E : Type*} {r : ℕ}

/-- A chirotope of rank `r` on `E`: an alternating map from the `r`-tuples to the signs that is not
zero and satisfies the combinatorial form of the Grassmann–Plücker relations. -/
@[ext]
structure Chirotope (E : Type*) (r : ℕ) where
  /-- The orientation of an `r`-tuple. -/
  toFun : (Fin r → E) → SignType
  /-- Some tuple is a basis. -/
  exists_ne_zero : ∃ x, toFun x ≠ 0
  /-- The exchange of two entries changes the sign. -/
  map_swap : ∀ x {i j}, i ≠ j → toFun (x ∘ Equiv.swap i j) = -toFun x
  /-- The exchange property. -/
  exchange : ∀ {x y}, toFun x * toFun y ≠ 0 → ∀ j, ∃ i,
    toFun (update x j (y i)) * toFun (update y i (x j)) = toFun x * toFun y

namespace Chirotope

instance : CoeFun (Chirotope E r) fun _ => (Fin r → E) → SignType := ⟨toFun⟩

variable (χ : Chirotope E r) {x y : Fin r → E} {i j k : Fin r} {e f g : E}

private theorem eq_zero_of_eq_neg : ∀ a : SignType, a = -a → a = 0 := by decide

/-- A chirotope is zero on tuples with two equal entries. -/
theorem apply_eq_zero (hij : i ≠ j) (h : x i = x j) : χ x = 0 := by
  refine eq_zero_of_eq_neg _ ((congrArg χ (funext fun l => ?_)).trans (χ.map_swap x hij))
  rw [Function.comp_apply]
  rcases eq_or_ne l i with rfl | h1
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne l j with rfl | h2
  · rw [Equiv.swap_apply_right, h]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem injective (h : χ x ≠ 0) : Injective x := fun i j hij => by
  by_contra h'
  exact h (χ.apply_eq_zero h' hij)

theorem apply_update_eq_zero (hij : i ≠ j) : χ (update x i (x j)) = 0 :=
  χ.apply_eq_zero hij (by rw [update_self, update_of_ne hij.symm])

/-- The exchange of two new entries. -/
theorem update_update_comm (hij : i ≠ j) (x : Fin r → E) (e f : E) :
    χ (update (update x i e) j f) = -χ (update (update x i f) j e) := by
  rw [← χ.map_swap _ hij]
  congr 1
  funext l
  rw [Function.comp_apply]
  rcases eq_or_ne l i with rfl | h1
  · rw [Equiv.swap_apply_left, update_self, update_of_ne hij, update_self]
  rcases eq_or_ne l j with rfl | h2
  · rw [Equiv.swap_apply_right, update_self, update_of_ne hij, update_self]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, update_of_ne h2, update_of_ne h2, update_of_ne h1,
      update_of_ne h1]

/-! ### Circuits and cocircuits -/

/-- The sign vector `e ↦ χ (x₁, …, e, …, x_r)` with `e` at the place `j`. -/
def cocircuitVector (x : Fin r → E) (j : Fin r) (e : E) : SignType := χ (update x j e)

theorem cocircuitVector_apply_self : χ.cocircuitVector x j (x j) = χ x := by
  rw [cocircuitVector, update_eq_self]

theorem cocircuitVector_apply_of_ne (hij : i ≠ j) : χ.cocircuitVector x j (x i) = 0 :=
  χ.apply_update_eq_zero hij.symm

open Classical in
/-- The sign vector with the value `χ x` at `f`, the value `-χ (x₁, …, f, …, x_r)`, with `f` at the
place `i`, at `x i`, and `0` at the other elements. -/
noncomputable def circuitVector (x : Fin r → E) (f : E) : E → SignType :=
  update (extend x (fun i => -χ (update x i f)) 0) f (χ x)

@[simp]
theorem circuitVector_apply_self : χ.circuitVector x f f = χ x := by
  classical
  rw [circuitVector, update_self]

theorem circuitVector_apply (h : χ x ≠ 0) (hf : f ∉ Set.range x) (i : Fin r) :
    χ.circuitVector x f (x i) = -χ (update x i f) := by
  classical
  rw [circuitVector, update_of_ne fun h' => hf ⟨i, h'⟩, (χ.injective h).extend_apply]

theorem circuitVector_apply_of_notMem (hg : g ≠ f) (hgx : g ∉ Set.range x) :
    χ.circuitVector x f g = 0 := by
  classical
  rw [circuitVector, update_of_ne hg, extend_apply' _ _ _ hgx, Pi.zero_apply]

/-- The signed circuits of a chirotope. -/
def circuitSet : Set (E → SignType) := {C | ∃ x f, χ x ≠ 0 ∧ f ∉ Set.range x ∧
  (C = χ.circuitVector x f ∨ C = -χ.circuitVector x f)}

/-- The signed cocircuits of a chirotope. -/
def cocircuitSet : Set (E → SignType) := {D | D ≠ 0 ∧ ∃ x j,
  (D = χ.cocircuitVector x j ∨ D = -χ.cocircuitVector x j)}

/-- A criterion for orthogonality. -/
theorem orth_of_forall {X Y : E → SignType}
    (h : ∀ g, X g * Y g ≠ 0 → ∃ g', X g' * Y g' = -(X g * Y g)) : X ⟂ₛ Y := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨g', h'⟩ := h g (by rw [hg]; decide)
    exact ⟨g', h'.trans (by rw [hg])⟩
  · rintro ⟨g, hg⟩
    obtain ⟨g', h'⟩ := h g (by rw [hg]; decide)
    exact ⟨g', h'.trans (by rw [hg]; decide)⟩

/-- The circuit and cocircuit vectors of a chirotope are orthogonal. -/
theorem orth_circuitVector (h : χ x ≠ 0) (hf : f ∉ Set.range x) (y : Fin r → E) (k : Fin r) :
    χ.circuitVector x f ⟂ₛ χ.cocircuitVector y k := by
  refine orth_of_forall fun g hg => ?_
  by_cases hgf : g = f
  · subst hgf
    rw [circuitVector_apply_self, cocircuitVector] at hg ⊢
    obtain ⟨i, hi⟩ := χ.exchange (mul_comm (χ x) _ ▸ hg) k
    rw [update_self, update_idem] at hi
    exact ⟨x i, by rw [χ.circuitVector_apply h hf, cocircuitVector, neg_mul, mul_comm, hi,
      mul_comm]⟩
  by_cases hgx : g ∈ Set.range x
  swap
  · rw [χ.circuitVector_apply_of_notMem hgf hgx, zero_mul] at hg
    exact absurd rfl hg
  obtain ⟨i, rfl⟩ := hgx
  rw [χ.circuitVector_apply h hf, cocircuitVector] at hg ⊢
  have hg' : χ (update y k (x i)) * χ (update x i f) ≠ 0 := fun h' => hg (by
    rw [neg_mul, mul_comm, h', neg_zero_aux])
  obtain ⟨l, hl⟩ := χ.exchange hg' k
  rw [update_self, update_idem] at hl
  rcases eq_or_ne l i with rfl | hli
  · rw [update_self, update_idem, update_eq_self] at hl
    exact ⟨f, by rw [circuitVector_apply_self, cocircuitVector, mul_comm, hl, neg_mul, neg_neg,
      mul_comm]⟩
  · rw [update_of_ne hli, χ.update_update_comm hli.symm, update_eq_self] at hl
    exact ⟨x l, by
      rw [χ.circuitVector_apply h hf, cocircuitVector]
      exact aux _ _ _ _ hl⟩
where
  aux : ∀ a b c d : SignType, a * -b = c * d → -b * a = -(-d * c) := by decide
  neg_zero_aux : -(0 : SignType) = 0 := by decide

private theorem neg_ne_zero_aux : ∀ a : SignType, a ≠ 0 → -a ≠ 0 := by decide

/-- There is a basis with as many elements as possible in a given set. -/
theorem exists_maximal_basis [Finite E] (A : Set E) :
    ∃ x, χ x ≠ 0 ∧ ∀ k, x k ∉ A → ∀ a ∈ A, χ (update x k a) = 0 := by
  obtain ⟨x, hx, hmax⟩ := (Set.toFinite {x | χ x ≠ 0}).exists_maximalFor
    (fun x => {i | x i ∈ A}.ncard) _ χ.exists_ne_zero
  refine ⟨x, hx, fun k hk a ha => ?_⟩
  by_contra h
  have hlt : {i | x i ∈ A} ⊂ {i | update x k a i ∈ A} := by
    refine (Set.ssubset_iff_of_subset fun i hi => ?_).mpr ⟨k, ?_, hk⟩
    · have hik : i ≠ k := fun h => hk (h ▸ hi)
      rwa [Set.mem_ofPred_eq, update_of_ne hik]
    · rwa [Set.mem_ofPred_eq, update_self]
  have h1 := Set.ncard_lt_ncard hlt
  exact absurd (hmax h h1.le) (not_le.mpr h1)

/-- The circuit and cocircuit vectors of a chirotope form an orthogonal pair with the painting
property. -/
theorem isDualPair [Finite E] : IsDualPair χ.circuitSet χ.cocircuitSet where
  neg_mem_left := by
    rintro _ ⟨x, f, h, hf, rfl | rfl⟩
    exacts [⟨x, f, h, hf, Or.inr rfl⟩, ⟨x, f, h, hf, Or.inl (neg_neg _)⟩]
  neg_mem_right := by
    rintro _ ⟨h0, x, j, rfl | rfl⟩
    exacts [⟨mt neg_eq_zero_iff.mp h0, x, j, Or.inr rfl⟩,
      ⟨mt neg_eq_zero_iff.mp h0, x, j, Or.inl (neg_neg _)⟩]
  orth := by
    rintro _ _ ⟨x, f, h, hf, rfl | rfl⟩ ⟨-, y, j, rfl | rfl⟩
    exacts [χ.orth_circuitVector h hf y j, (χ.orth_circuitVector h hf y j).neg_right,
      (χ.orth_circuitVector h hf y j).symm.neg_right.symm,
      (χ.orth_circuitVector h hf y j).symm.neg_right.symm.neg_right]
  painting f A := by
    obtain ⟨x, hx, key⟩ := χ.exists_maximal_basis (A \ {f})
    by_cases h : ∃ k, x k ∉ A \ {f} ∧ χ (update x k f) ≠ 0
    · obtain ⟨k, hk, hkf⟩ := h
      exact Or.inr ⟨χ.cocircuitVector x k, ⟨fun h => hkf (congrFun h f), x, k, Or.inl rfl⟩, hkf,
        fun g hg hgf => key k hk g ⟨hg, hgf⟩⟩
    · push Not at h
      have hf : f ∉ Set.range x := by
        rintro ⟨k, rfl⟩
        exact hx (by simpa using h k fun h => h.2 rfl)
      refine Or.inl ⟨χ.circuitVector x f, ⟨x, f, hx, hf, Or.inl rfl⟩,
        by rwa [circuitVector_apply_self], fun g hg hgf => ?_⟩
      by_cases hgx : g ∈ Set.range x
      · obtain ⟨i, rfl⟩ := hgx
        rw [χ.circuitVector_apply hx hf, h i fun h => hg h.1]
        rfl
      · exact χ.circuitVector_apply_of_notMem hgf hgx

/-! ### The oriented matroid of a chirotope -/

/-- **The oriented matroid of a chirotope.** The covectors are the sign vectors that are orthogonal
to the circuit vectors. -/
def toOrientedMatroid [Finite E] : OrientedMatroid E := χ.isDualPair.toOrientedMatroid

private theorem inc_aux₁ : ∀ a b c d : SignType, a ≠ 0 → c ≠ 0 → a * d = b * c →
    d = (c * a) * b := by decide

private theorem inc_aux₂ : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a * b = 1 ∨ a * b = -1 := by decide

private theorem inc_aux₃ : ∀ a b : SignType, (a = b ∨ a = -b) → (a = 0 ↔ b = 0) := by decide

/-- Cocircuit vectors whose zero sets are contained in each other are equal up to sign. -/
theorem cocircuitVector_eq_or (hy : χ.cocircuitVector y k ≠ 0)
    (h : zeros (χ.cocircuitVector x j) ⊆ zeros (χ.cocircuitVector y k)) :
    χ.cocircuitVector y k = χ.cocircuitVector x j ∨
      χ.cocircuitVector y k = -χ.cocircuitVector x j := by
  obtain ⟨f, hf⟩ : ∃ f, χ.cocircuitVector y k f ≠ 0 := by
    by_contra! h'
    exact hy (funext h')
  have hfx : χ.cocircuitVector x j f ≠ 0 := fun h' => hf (h h')
  have key : ∀ e, χ.cocircuitVector x j e ≠ 0 → χ.cocircuitVector y k f * χ.cocircuitVector x j e =
      χ.cocircuitVector y k e * χ.cocircuitVector x j f := fun e he => by
    obtain ⟨i, hi⟩ := χ.exchange (x := update y k f) (y := update x j e) (mul_ne_zero hf he) k
    rw [update_self, update_idem] at hi
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, update_idem] at hi
      exact hi.symm
    · rw [update_of_ne hij] at hi
      have h1 : χ (update y k (x i)) = 0 := h (χ.cocircuitVector_apply_of_ne hij)
      rw [h1, zero_mul] at hi
      exact absurd hi.symm (mul_ne_zero hf he)
  have h2 : ∀ e, χ.cocircuitVector y k e =
      (χ.cocircuitVector y k f * χ.cocircuitVector x j f) * χ.cocircuitVector x j e := fun e => by
    by_cases he : χ.cocircuitVector x j e = 0
    · rw [h he, he, mul_zero]
    · rw [mul_right_comm, key e he, mul_assoc]
      exact aux _ _ hfx
  rcases inc_aux₂ _ _ hf hfx with h3 | h3
  · exact Or.inl (funext fun e => by rw [h2 e, h3, one_mul])
  · exact Or.inr (funext fun e => by rw [h2 e, h3, neg_one_mul, Pi.neg_apply])
where
  aux : ∀ a b : SignType, b ≠ 0 → a = a * (b * b) := by decide

variable [Finite E]

/-- **The cocircuits of the oriented matroid of a chirotope.** -/
theorem cocircuits_toOrientedMatroid : χ.toOrientedMatroid.cocircuits = χ.cocircuitSet := by
  refine χ.isDualPair.cocircuits_toOrientedMatroid (fun h => h.1 rfl) ?_
  rintro X Y ⟨hX0, x, j, hX⟩ ⟨hY0, y, k, hY⟩ h
  have hzX : zeros X = zeros (χ.cocircuitVector x j) :=
    hX.elim (fun h => h ▸ rfl) fun h => h ▸ zeros_neg _
  have hzY : zeros Y = zeros (χ.cocircuitVector y k) :=
    hY.elim (fun h => h ▸ rfl) fun h => h ▸ zeros_neg _
  have hy : χ.cocircuitVector y k ≠ 0 := by
    rwa [Ne, ← zeros_eq_univ_iff, ← hzY, zeros_eq_univ_iff]
  have h1 := χ.cocircuitVector_eq_or hy (by rwa [← hzX, ← hzY])
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> rcases h1 with h1 | h1 <;>
    simp [h1]

omit [Finite E] in
/-- A sign vector orthogonal to the cocircuits that vanishes outside `{x₁, …, x_r, f}`, where `x` is
a basis, is a multiple of a circuit vector. -/
theorem eq_mul_circuitVector (hx : χ x ≠ 0) (hf : f ∉ Set.range x) {Y : E → SignType}
    (hY : Y ∈ orthogonal χ.cocircuitSet) (h0 : ∀ g, g ≠ f → g ∉ Set.range x → Y g = 0) (g : E) :
    Y g = (Y f * χ x) * χ.circuitVector x f g := by
  by_cases hgf : g = f
  · subst hgf
    rw [circuitVector_apply_self]
    exact aux₁ _ _ hx
  by_cases hgx : g ∈ Set.range x
  swap
  · rw [h0 g hgf hgx, χ.circuitVector_apply_of_notMem hgf hgx, mul_zero]
  obtain ⟨i, rfl⟩ := hgx
  rw [χ.circuitVector_apply hx hf]
  have h1 : χ.cocircuitVector x i ⟂ₛ Y := hY _ ⟨fun h => hx (by
    rw [← χ.cocircuitVector_apply_self (j := i), h, Pi.zero_apply]), x, i, Or.inl rfl⟩
  -- the only products that can be different from zero are those at `x i` and at `f`
  have h2 : ∀ a, χ.cocircuitVector x i a * Y a ≠ 0 → a = x i ∨ a = f := fun a ha => by
    by_contra! h3
    by_cases hax : a ∈ Set.range x
    · obtain ⟨l, rfl⟩ := hax
      rw [χ.cocircuitVector_apply_of_ne fun h => h3.1 (congrArg x h), zero_mul] at ha
      exact ha rfl
    · rw [h0 a h3.2 hax, mul_zero] at ha
      exact ha rfl
  have h4 : ∀ s : SignType, s ≠ 0 → ((∃ a, χ.cocircuitVector x i a * Y a = s) ↔
      χ x * Y (x i) = s ∨ χ (update x i f) * Y f = s) := fun s hs => by
    constructor
    · rintro ⟨a, ha⟩
      rcases h2 a (ha ▸ hs) with rfl | rfl
      · exact Or.inl (χ.cocircuitVector_apply_self (x := x) (j := i) ▸ ha)
      · exact Or.inr ha
    · rintro (h | h)
      · exact ⟨x i, by rw [cocircuitVector_apply_self, h]⟩
      · exact ⟨f, h⟩
  rw [Orth, h4 1 (by decide), h4 (-1) (by decide)] at h1
  exact aux₂ _ _ _ _ hx h1
where
  aux₁ : ∀ a b : SignType, b ≠ 0 → a = a * b * b := by decide
  aux₂ : ∀ a b c d : SignType, a ≠ 0 → (a * b = 1 ∨ c * d = 1 ↔ a * b = -1 ∨ c * d = -1) →
    b = d * a * -c := by decide

/-- **The circuits of the oriented matroid of a chirotope.** -/
theorem circuits_toOrientedMatroid : χ.toOrientedMatroid.circuits = χ.circuitSet := by
  refine χ.isDualPair.circuits_toOrientedMatroid ?_ ?_
  · rintro ⟨x, f, hx, -, h | h⟩
    · exact hx (by rw [← χ.circuitVector_apply_self (f := f), ← h, Pi.zero_apply])
    · refine hx (aux₀ _ ?_)
      rw [← χ.circuitVector_apply_self (f := f)]
      exact (congrFun h f).symm
  rintro X Y ⟨x, f, hx, hf, hX⟩ hY h
  have hzX : zeros X = zeros (χ.circuitVector x f) :=
    hX.elim (fun h => h ▸ rfl) fun h => h ▸ zeros_neg _
  have hYo : Y ∈ orthogonal χ.cocircuitSet := fun D hD => (χ.isDualPair.orth hY hD).symm
  have h1 := χ.eq_mul_circuitVector hx hf hYo fun g hg hgx => h (by
    rw [hzX]
    exact χ.circuitVector_apply_of_notMem hg hgx)
  have hYf : Y f ≠ 0 := fun h2 => by
    have h3 : Y = 0 := funext fun g => by rw [h1 g, h2, zero_mul, zero_mul, Pi.zero_apply]
    obtain ⟨y, e, hy, -, h4⟩ := hY
    have h5 := (inc_aux₃ (Y e) _ (h4.imp (congrFun · e) (congrFun · e))).mp (congrFun h3 e)
    exact hy (χ.circuitVector_apply_self ▸ h5)
  have h2 : Y = χ.circuitVector x f ∨ Y = -χ.circuitVector x f := by
    rcases inc_aux₂ _ _ hYf hx with h3 | h3
    · exact Or.inl (funext fun g => by rw [h1 g, h3, one_mul])
    · exact Or.inr (funext fun g => by rw [h1 g, h3, neg_one_mul, Pi.neg_apply])
  rcases hX with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
where
  aux₀ : ∀ a : SignType, -a = 0 → a = 0 := by decide

/-! ### The underlying matroid -/

theorem cocircuitVector_mem_covectors (x : Fin r → E) (j : Fin r) :
    χ.cocircuitVector x j ∈ χ.toOrientedMatroid.covectors := by
  by_cases h : χ.cocircuitVector x j = 0
  · rw [h]
    exact χ.toOrientedMatroid.zero_mem
  · exact χ.isDualPair.right_subset_covectors ⟨h, x, j, Or.inl rfl⟩

/-- The tuples with a nonzero sign are bases of the underlying matroid. -/
theorem isBase_range (hx : χ x ≠ 0) : χ.toOrientedMatroid.toMatroid.IsBase (Set.range x) := by
  rw [Matroid.isBase_iff_indep_closure_eq, OrientedMatroid.ground_toMatroid]
  refine ⟨?_, Set.eq_univ_of_forall fun f => OrientedMatroid.mem_closure_toMatroid.mpr
    fun X hX h => ?_⟩
  · rw [OrientedMatroid.indep_toMatroid]
    rintro _ ⟨i, rfl⟩
    refine ⟨χ.cocircuitVector x i, χ.cocircuitVector_mem_covectors x i,
      by rwa [cocircuitVector_apply_self], ?_⟩
    rintro _ ⟨l, rfl⟩ hl
    exact χ.cocircuitVector_apply_of_ne fun h => hl (h ▸ rfl)
  · by_contra hXf
    have hf : f ∉ Set.range x := fun h' => hXf (h f h')
    have h1 : χ.circuitVector x f ⟂ₛ X := hX _ ⟨x, f, hx, hf, Or.inl rfl⟩
    have h2 : ∀ g, g ≠ f → χ.circuitVector x f g * X g = 0 := fun g hgf => by
      by_cases hgx : g ∈ Set.range x
      · rw [h g hgx, mul_zero]
      · rw [χ.circuitVector_apply_of_notMem hgf hgx, zero_mul]
    refine absurd (eq_zero_of_orth h1 h2) ?_
    rw [circuitVector_apply_self]
    exact mul_ne_zero hx hXf
where
  aux : ∀ a : SignType, a ≠ 0 → a = 1 ∨ a = -1 := by decide
  eq_zero_of_orth {X Y : E → SignType} {f : E} (h : X ⟂ₛ Y) (h' : ∀ g, g ≠ f → X g * Y g = 0) :
      X f * Y f = 0 := by
    by_contra h0
    have key : ∀ s : SignType, s ≠ 0 → ((∃ g, X g * Y g = s) ↔ X f * Y f = s) := fun s hs =>
      ⟨fun ⟨g, hg⟩ => by
        by_cases hgf : g = f
        · exact hgf ▸ hg
        · exact absurd ((h' g hgf).symm.trans hg).symm hs, fun h => ⟨f, h⟩⟩
    rw [Orth, key 1 (by decide), key (-1) (by decide)] at h
    rcases aux _ h0 with h1 | h1
    · exact absurd (h1.symm.trans (h.mp h1)) (by decide)
    · exact absurd (h1.symm.trans (h.mpr h1)) (by decide)

/-- **The bases of the underlying matroid of a chirotope** are the sets of the entries of the tuples
with a nonzero sign. -/
theorem isBase_toMatroid_iff {B : Set E} :
    χ.toOrientedMatroid.toMatroid.IsBase B ↔ ∃ x, χ x ≠ 0 ∧ Set.range x = B := by
  refine ⟨fun hB => ?_, fun ⟨x, hx, h⟩ => h ▸ χ.isBase_range hx⟩
  obtain ⟨x, hx, hmax⟩ := χ.exists_maximal_basis B
  refine ⟨x, hx, (χ.isBase_range hx).eq_of_subset_isBase hB ?_⟩
  rintro _ ⟨k, rfl⟩
  by_contra hk
  -- the cocircuit vector for the place `k` vanishes on `B`
  have h1 : x k ∈ χ.toOrientedMatroid.toMatroid.closure B := hB.closure_eq ▸ Set.mem_univ _
  have h2 := OrientedMatroid.mem_closure_toMatroid.mp h1 _ (χ.cocircuitVector_mem_covectors x k)
    (hmax k hk)
  rw [cocircuitVector_apply_self] at h2
  exact hx h2

/-- The rank of the oriented matroid of a chirotope of rank `r` is `r`. -/
theorem rank_toOrientedMatroid : χ.toOrientedMatroid.rank = r := by
  obtain ⟨x, hx⟩ := χ.exists_ne_zero
  have h := (χ.isBase_range hx).encard_eq_eRank
  rw [← Set.image_univ, (χ.injective hx).encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ← OrientedMatroid.coe_rank] at h
  exact_mod_cast h.symm

/-! ### Vector configurations -/

section Vectors

open Module

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Cramer's rule. -/
theorem det_smul_eq_sum (b : Basis (Fin r) K V) (y : Fin r → V) (hy : b.det y ≠ 0) (u : V) :
    b.det y • u = ∑ i, b.det (update y i u) • y i := by
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det b).mpr hy.isUnit
  let c := Basis.mk hli hsp.ge
  have hu : u = ∑ i, c.repr u i • y i := by
    conv_lhs => rw [← c.sum_repr u]
    simp [c]
  have h1 : ∀ i, b.det (update y i u) = b.det y * c.repr u i := fun i => by
    conv_lhs => rw [hu]
    rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i]
    · rw [AlternatingMap.map_update_smul, update_eq_self, smul_eq_mul, mul_comm]
    · intro l _ hl
      rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hl.symm, smul_zero]
    · simp
  conv_lhs => rw [hu, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h1 i, mul_smul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The Grassmann–Plücker relation for a determinant. -/
theorem det_mul_det_eq_sum (b : Basis (Fin r) K V) (x y : Fin r → V) (hy : b.det y ≠ 0)
    (j : Fin r) :
    b.det x * b.det y = ∑ i, b.det (update x j (y i)) * b.det (update y i (x j)) := by
  have h := congrArg (b.det.toMultilinearMap.toLinearMap x j) (det_smul_eq_sum b y hy (x j))
  rw [map_smul, map_sum] at h
  simp only [map_smul, MultilinearMap.toLinearMap_apply, update_eq_self, smul_eq_mul,
    AlternatingMap.coe_multilinearMap] at h
  rw [mul_comm, h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- If a sum is not zero, then some term has the sign of the sum. -/
private theorem exists_sign_eq {ι : Type*} [Fintype ι] (t : ι → K) (h : ∑ i, t i ≠ 0) :
    ∃ i, SignType.sign (t i) = SignType.sign (∑ i, t i) := by
  by_contra! hcon
  rcases h.lt_or_gt with h | h
  · refine absurd (Finset.sum_nonneg fun i _ => ?_) (not_le.mpr h)
    by_contra! hi
    exact hcon i (by rw [sign_neg hi, sign_neg h])
  · refine absurd (Finset.sum_nonpos fun i _ => ?_) (not_le.mpr h)
    by_contra! hi
    exact hcon i (by rw [sign_pos hi, sign_pos h])

/-- If a sum is zero, then for every nonzero term there is one with the opposite sign. -/
private theorem exists_sign_eq_neg {ι : Type*} [Fintype ι] {t : ι → K} (h : ∑ i, t i = 0) {a : ι}
    (ha : t a ≠ 0) : ∃ i, SignType.sign (t i) = -SignType.sign (t a) := by
  classical
  have h1 : ∑ i, update t a 0 i = -t a := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ a), zero_add, eq_neg_iff_add_eq_zero,
      Finset.sum_sdiff_eq_sub (Finset.subset_univ _), h]
    simp
  obtain ⟨i, hi⟩ := exists_sign_eq (update t a 0) (by rw [h1]; exact neg_ne_zero.mpr ha)
  rw [h1, Left.sign_neg] at hi
  by_cases hia : i = a
  · rw [hia, update_self, sign_zero] at hi
    exact absurd hi.symm (neg_ne_zero_aux _ (mt sign_eq_zero_iff.mp ha))
  · exact ⟨i, by rwa [update_of_ne hia] at hi⟩

/-- The signs of the determinants of the `r`-tuples of a configuration of vectors that spans a space
of dimension `r` over an ordered field. -/
def ofVectors (b : Basis (Fin r) K V) (v : E → V) (hv : Submodule.span K (Set.range v) = ⊤) :
    Chirotope E r where
  toFun x := SignType.sign (b.det (v ∘ x))
  exists_ne_zero := by
    obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range v)
    rw [hv] at hspan
    let c : Basis s K V := Basis.mk hli (by rw [Subtype.range_coe, hspan])
    let e : Fin r ≃ s := b.indexEquiv c
    choose g hg using fun i => hs (e i).2
    refine ⟨g, ?_⟩
    have h1 : v ∘ g = c.reindex e.symm := funext fun i => by simp [hg, c]
    rw [h1, Ne, sign_eq_zero_iff]
    exact (b.isUnit_det _).ne_zero
  map_swap x i j hij := by
    rw [← Function.comp_assoc, AlternatingMap.map_swap _ _ hij, Left.sign_neg]
  exchange := by
    intro x y h j
    rw [← sign_mul] at h
    have h0 : b.det (v ∘ x) * b.det (v ∘ y) ≠ 0 := fun h' => h (by rw [h', sign_zero])
    have h1 := det_mul_det_eq_sum b (v ∘ x) (v ∘ y) (right_ne_zero_of_mul h0) j
    rw [h1] at h0
    obtain ⟨i, hi⟩ := exists_sign_eq _ h0
    refine ⟨i, ?_⟩
    rw [← sign_mul, ← sign_mul, h1, ← hi, comp_update, comp_update]
    rfl

variable (b : Basis (Fin r) K V) (v : E → V) (hv : Submodule.span K (Set.range v) = ⊤)

omit [Finite E] in
theorem ofVectors_apply (x : Fin r → E) :
    ofVectors b v hv x = SignType.sign (b.det (v ∘ x)) := rfl

omit [Finite E] in
/-- For vectors in `ℝ ^ r` the chirotope is the family of signs `TopComb.chirotope`. -/
theorem ofVectors_basisFun (v : E → Fin r → ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (x : Fin r → E) : ofVectors (Pi.basisFun ℝ (Fin r)) v hv x = TopComb.chirotope v x := by
  rw [ofVectors_apply, Pi.basisFun_det]
  rfl

/-- **The chirotope of a vector configuration** defines the oriented matroid of the configuration:
if the vectors `v e` span a space of dimension `r` over an ordered field, then the signs of the
determinants of the `r`-tuples define the oriented matroid whose covectors are the signs of the
values of the linear functionals. -/
theorem toOrientedMatroid_ofVectors :
    (ofVectors b v hv).toOrientedMatroid = OrientedMatroid.ofVectors K v := by
  set χ := ofVectors b v hv
  -- the linear functionals are orthogonal to the circuit vectors
  have h1 : (OrientedMatroid.ofVectors K v).covectors ⊆ χ.toOrientedMatroid.covectors := by
    rintro Y ⟨φ, hφ⟩ C ⟨x, f, hx, hf, hC⟩
    suffices H : χ.circuitVector x f ⟂ₛ Y by
      rcases hC with rfl | rfl
      exacts [H, H.symm.neg_right.symm]
    have hdet : b.det (v ∘ x) ≠ 0 := fun h => hx (by rw [ofVectors_apply, h, sign_zero])
    -- the terms of the linear relation of `v f` and the vectors `v (x i)`
    let p : Option (Fin r) → E := fun a => a.elim f x
    let t : Option (Fin r) → K := fun a => a.elim (b.det (v ∘ x) * φ (v f))
      fun i => -(b.det (update (v ∘ x) i (v f)) * φ (v (x i)))
    have ht : ∑ a, t a = 0 := by
      have h2 := congrArg φ (det_smul_eq_sum b (v ∘ x) hdet (v f))
      rw [map_smul, map_sum] at h2
      simp only [map_smul, smul_eq_mul, Function.comp_apply] at h2
      rw [Fintype.sum_option]
      simp only [t, Option.elim, Finset.sum_neg_distrib, h2, add_neg_cancel]
    have hp : ∀ a, χ.circuitVector x f (p a) * Y (p a) = SignType.sign (t a) := by
      rintro (_ | i)
      · change χ.circuitVector x f f * Y f = SignType.sign (b.det (v ∘ x) * φ (v f))
        rw [circuitVector_apply_self, sign_mul, hφ]
        rfl
      · change χ.circuitVector x f (x i) * Y (x i) =
          SignType.sign (-(b.det (update (v ∘ x) i (v f)) * φ (v (x i))))
        rw [χ.circuitVector_apply hx hf, Left.sign_neg, sign_mul, hφ, ofVectors_apply, comp_update,
          neg_mul]
    refine orth_of_forall fun g hg => ?_
    obtain ⟨a, rfl⟩ : ∃ a, p a = g := by
      by_cases hgf : g = f
      · exact ⟨none, hgf.symm⟩
      by_cases hgx : g ∈ Set.range x
      · obtain ⟨i, rfl⟩ := hgx
        exact ⟨some i, rfl⟩
      · rw [χ.circuitVector_apply_of_notMem hgf hgx, zero_mul] at hg
        exact absurd rfl hg
    rw [hp] at hg
    obtain ⟨a', ha'⟩ := exists_sign_eq_neg ht (mt sign_eq_zero_iff.mpr hg)
    exact ⟨p a', by rw [hp, hp, ha']⟩
  -- the cocircuit vectors are given by linear functionals
  have h2 : χ.cocircuitSet ⊆ (OrientedMatroid.ofVectors K v).covectors := by
    have key : ∀ x j, χ.cocircuitVector x j ∈ (OrientedMatroid.ofVectors K v).covectors :=
      fun x j => ⟨b.det.toMultilinearMap.toLinearMap (v ∘ x) j, fun e => by
        rw [cocircuitVector, ofVectors_apply, comp_update]
        rfl⟩
    rintro _ ⟨-, x, j, rfl | rfl⟩
    exacts [key x j, (OrientedMatroid.ofVectors K v).neg_mem (key x j)]
  refine OrientedMatroid.ext (Set.Subset.antisymm ?_ h1)
  rw [← OrientedMatroid.orthogonal_vectors (OrientedMatroid.ofVectors K v),
    ← OrientedMatroid.orthogonal_vectors χ.toOrientedMatroid]
  refine orthogonal_anti ?_
  rw [show χ.toOrientedMatroid.vectors = orthogonal χ.cocircuitSet from
    χ.isDualPair.vectors_toOrientedMatroid]
  exact orthogonal_anti h2

end Vectors

end Chirotope

end TopComb
