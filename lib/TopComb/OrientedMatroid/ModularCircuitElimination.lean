module

public import TopComb.MatroidGeometry.ModularCircuits
public import TopComb.OrientedMatroid.DualPair

/-!
# Signed circuits by elimination between modular pairs

Let `𝒞` be a symmetric set of nonzero sign vectors on a finite set such that no support contains
another one and such that elements with the same support agree up to sign. Then `𝒞` is the set of
signed circuits of an oriented matroid if and only if elimination of an element `e` with a second
element `f` that is not lost holds for those pairs whose supports are a modular pair in the family
of the supports.

## Main definitions

* `HasOrientedElimination 𝒞 X Y`: the oriented elimination property between `X` and `Y`.
* `IsModularSignedCircuitSet 𝒞`: the supports are the circuits of a matroid, and oriented
  elimination holds between modular pairs.

## Main results

* `IsModularSignedCircuitSet.exists_orth`: every cocircuit of the matroid has a signature that is
  orthogonal to all elements of `𝒞`.
* `isModularSignedCircuitSet_iff`: `IsModularSignedCircuitSet` is equivalent to the usual axioms
  `IsSignedCircuitSet`, with elimination between all pairs.
* `isSignedCircuitSet_iff_modular`: the condition on the matroid follows from elimination between
  modular pairs.
* `exists_circuits_eq_iff_modular`: the same for the circuits of an `OrientedMatroid`.

## Implementation notes

For the step from modular pairs to all pairs, let `K` be a cocircuit. The circuits that meet `K` in
two given elements `b` and `c` are connected by modular pairs, so the product of the signs at `b`
and `c` is the same for all of them. This gives a signature of `K` that is orthogonal to these
circuits. For a circuit that meets `K` in more elements, orthogonality follows by induction from
modular elimination. Orthogonal signatures of the circuits and the cocircuits define an oriented
matroid (`IsDualPair`).

## References

* E. Delucchi, *Modular elimination in matroids and oriented matroids*, European J. Combin. 32
  (2011), 339–343, arXiv:1002.2357.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999, Section 3.6.
-/

@[expose] public section

namespace TopComb

open SignVector MatroidGeometry Function

variable {E : Type*} {X Y Z : E → SignType} {e f a b c : E} {𝒞 : Set (E → SignType)}
  {M : Matroid E} {K : Set E}

/-- **The oriented elimination property** between `X` and `Y`: if `X` and `Y` are opposite at `e`
and not both zero and not opposite at `f`, then there is a `Z ∈ 𝒞` with `Z e = 0` and `Z f ≠ 0`, all
of whose nonzero values are values of `X` or of `Y`. This is the usual axiom; in arXiv:1002.2357 the
condition on `f` is written as `X f ≠ Y f`. -/
def HasOrientedElimination (𝒞 : Set (E → SignType)) (X Y : E → SignType) : Prop :=
  ∀ e f, X e = -Y e → X e ≠ 0 → X f ≠ -Y f →
    ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f ≠ 0 ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g

/-- **The definition of signed circuits by modular elimination.** The set `𝒞` is symmetric, elements
with the same support agree up to sign, the supports are the circuits of a matroid, and the
oriented elimination property holds if the supports are a modular pair of circuits. Definition 2 of
arXiv:1002.2357. -/
structure IsModularSignedCircuitSet (𝒞 : Set (E → SignType)) : Prop where
  /-- The opposite of a circuit is a circuit. -/
  neg_mem : ∀ X ∈ 𝒞, -X ∈ 𝒞
  /-- Elements with the same support agree up to sign. -/
  simple : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, support Y = support X → X = Y ∨ X = -Y
  /-- The supports are the circuits of a matroid. -/
  exists_matroid : ∃ M : Matroid E, M.E = Set.univ ∧ ∀ C, M.IsCircuit C ↔ C ∈ support '' 𝒞
  /-- Oriented elimination holds between modular pairs. -/
  elim : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, IsModularPairIn (support '' 𝒞) (support X) (support Y) →
    HasOrientedElimination 𝒞 X Y

/-! ### Signatures of the cocircuits -/

private theorem sign_eq_or : ∀ x y : SignType, x ≠ 0 → y ≠ 0 → x = y ∨ x = -y := by decide

private theorem sign_ne_neg : ∀ x y : SignType, x ≠ 0 → x = y → x ≠ -y := by decide

private theorem sign_mul_eq : ∀ x y : SignType, x ≠ 0 → x * y = -(1 * -(x * y)) := by decide

private theorem sign_mul_eq_one : ∀ x : SignType, x ≠ 0 → x * x = 1 := by decide

private theorem sign_of_nonneg : ∀ x y z w : SignType, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 →
    x * y = -(z * w) → 0 ≤ x * z → ¬0 ≤ y * w := by decide

private theorem sign_opp : ∀ x y z : SignType, x ≠ 0 → z ≠ 0 → 0 ≤ x * z → ¬0 ≤ y * z →
    x = -y := by decide

private theorem support_neg_sign (X : E → SignType) : support (-X) = support X :=
  Set.ext fun e => not_congr (by simp)

private theorem support_subset_union (h : ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g) :
    support Z ⊆ support X ∪ support Y := by
  intro g hg
  rcases h g with h | h | h
  · exact absurd h hg
  · exact Or.inl (mem_support.2 (h ▸ hg))
  · exact Or.inr (mem_support.2 (h ▸ hg))

section Matroid

variable [Finite E] (hneg : ∀ X ∈ 𝒞, -X ∈ 𝒞)
  (hsimple : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, support Y = support X → X = Y ∨ X = -Y)
  (hM : ∀ C, M.IsCircuit C ↔ C ∈ support '' 𝒞)
  (helim : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, IsModularPairIn {C | M.IsCircuit C} (support X) (support Y) →
    HasOrientedElimination 𝒞 X Y)
include hneg hsimple hM helim

/-- Two circuits that meet a cocircuit in the same two elements have the same product of the signs
at these elements. -/
private theorem mul_eq_mul (hK : M.IsCocircuit K) (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞)
    (hXK : support X ∩ K = {b, c}) (hYK : support Y ∩ K = {b, c}) :
    X b * X c = Y b * Y c := by
  have hsupp : ∀ {X}, X ∈ 𝒞 → M.IsCircuit (support X) := fun hX => (hM _).2 ⟨_, hX, rfl⟩
  have hb : ∀ {X : E → SignType}, support X ∩ K = {b, c} → X b ≠ 0 := fun h =>
    (h ▸ Set.mem_insert b {c} : b ∈ support _ ∩ K).1
  have hc : ∀ {X : E → SignType}, support X ∩ K = {b, c} → X c ≠ 0 := fun h =>
    (h ▸ Set.mem_insert_of_mem b rfl : c ∈ support _ ∩ K).1
  have hbK : b ∈ K := (hXK ▸ Set.mem_insert b {c} : b ∈ support X ∩ K).2
  -- the case of a modular pair with the same sign at `c`
  have key : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, IsModularPairIn {C | M.IsCircuit C} (support X) (support Y) →
      support X ∩ K = {b, c} → support Y ∩ K = {b, c} → X c = Y c → X b = Y b := by
    intro X hX Y hY hm hXK hYK hXYc
    refine (sign_eq_or _ _ (hb hXK) (hb hYK)).resolve_right fun hop => ?_
    obtain ⟨Z, hZ, hZb, hZc, hZs⟩ :=
      helim X hX Y hY hm b c hop (hb hXK) (sign_ne_neg _ _ (hc hXK) hXYc)
    refine (hsupp hZ).inter_isCocircuit_ne_singleton hK (e := c) (Set.Subset.antisymm ?_ ?_)
    · rintro x ⟨hx, hxK⟩
      have hx' : x ∈ ({b, c} : Set E) := (support_subset_union hZs hx).elim
        (fun h => hXK ▸ (⟨h, hxK⟩ : x ∈ support X ∩ K))
        fun h => hYK ▸ (⟨h, hxK⟩ : x ∈ support Y ∩ K)
      exact hx'.resolve_left fun h => hx (h ▸ hZb)
    · exact Set.singleton_subset_iff.2
        ⟨hZc, (hXK ▸ Set.mem_insert_of_mem b rfl : c ∈ support X ∩ K).2⟩
  -- the set of the products of the elements with a given support
  let φ : Set E → Set SignType := fun C => {s | ∃ X ∈ 𝒞, support X = C ∧ X b * X c = s}
  have hφ : ∀ {X}, X ∈ 𝒞 → φ (support X) = {X b * X c} := by
    refine fun {X} hX => Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨X, hX, rfl, rfl⟩)
    rintro s ⟨Y, hY, hYX, rfl⟩
    rcases hsimple X hX Y hY hYX with rfl | rfl
    · rfl
    · simp
  have hS : ∀ {X : E → SignType}, support X ⊆ Kᶜ ∪ {b, c} → X ∈ 𝒞 → b ∈ support X →
      support X ∩ K = {b, c} := by
    intro X hXS hX hbX
    have h1 : support X ∩ K ⊆ {b, c} := fun x hx => (hXS hx.1).resolve_left fun h => h hx.2
    refine h1.antisymm (Set.insert_subset ⟨hbX, hbK⟩ (Set.singleton_subset_iff.2 ?_))
    obtain ⟨x, hx, hxb⟩ :=
      ((hsupp hX).isCocircuit_inter_nontrivial hK ⟨b, hbX, hbK⟩).exists_ne b
    exact (h1 hx).resolve_left hxb ▸ hx
  have hS' : ∀ {X : E → SignType}, support X ∩ K = {b, c} → support X ⊆ Kᶜ ∪ {b, c} :=
    fun h x hx => (Classical.em (x ∈ K)).elim (fun h' => Or.inr (h ▸ ⟨hx, h'⟩)) Or.inl
  have h1 : φ (support X) = φ (support Y) := by
    refine eq_of_forall_isModularPairIn (S := Kᶜ ∪ {b, c}) (b := b) φ ?_ (hsupp hX) (hsupp hY)
      (hS' hXK) (hS' hYK) (hb hXK) (hb hYK)
    intro A B hAB hAS hBS hbA hbB
    obtain ⟨X, hX, rfl⟩ := (hM A).1 hAB.1
    obtain ⟨Y, hY, rfl⟩ := (hM B).1 hAB.2.1
    have hXK := hS hAS hX hbA
    have hYK := hS hBS hY hbB
    rw [hφ hX, hφ hY]
    rcases sign_eq_or _ _ (hc hXK) (hc hYK) with h | h
    · rw [key X hX Y hY hAB hXK hYK h, h]
    · have h2 := key X hX (-Y) (hneg Y hY) (by rwa [support_neg_sign]) hXK
        (by rwa [support_neg_sign]) h
      rw [h2, h, Pi.neg_apply, neg_mul_neg]
  rwa [hφ hX, hφ hY, Set.singleton_eq_singleton_iff] at h1

/-- Every cocircuit has a signature that is orthogonal to the circuits that meet it in two
elements. -/
private theorem exists_signature (hK : M.IsCocircuit K) :
    ∃ D : E → SignType, support D = K ∧ ∀ X ∈ 𝒞, ∀ b c, b ≠ c → support X ∩ K = {b, c} →
      X b * X c = -(D b * D c) := by
  classical
  obtain ⟨a, ha⟩ := hK.nonempty
  have hI : M.Indep {a} := Matroid.indep_singleton.2 (hK.isNonloop_of_mem ha)
  obtain ⟨B, hB, -, hBK⟩ := exists_isBase_inter_eq_singleton hK hI (a := a)
    (Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ha))
  -- the signed fundamental circuits with value `1` at `a`
  have hex : ∀ b ∈ K, b ≠ a → ∃ X ∈ 𝒞, support X ⊆ insert b B ∧ support X ∩ K = {a, b} ∧
      X a = 1 := by
    intro b hb hba
    obtain ⟨C, hC, hCB, hCK⟩ := exists_isCircuit_inter_eq_pair hK hB hBK hb hba
    obtain ⟨X, hX, rfl⟩ := (hM C).1 hC
    have hXa : X a ≠ 0 := (hCK ▸ Set.mem_insert a {b} : a ∈ support X ∩ K).1
    rcases sign_eq_or _ 1 hXa (by decide) with h | h
    · exact ⟨X, hX, hCB, hCK, h⟩
    · exact ⟨-X, hneg X hX, by rwa [support_neg_sign], by rwa [support_neg_sign], by simp [h]⟩
  choose! W hW hWB hWK hWa using hex
  have hWb : ∀ b ∈ K, b ≠ a → W b b ≠ 0 := fun b hb hba =>
    (hWK b hb hba ▸ Set.mem_insert_of_mem a rfl : b ∈ support (W b) ∩ K).1
  let D : E → SignType := fun b => if b ∈ K then if b = a then 1 else -W b b else 0
  have hDa : D a = 1 := by simp [D, ha]
  have hDb : ∀ b ∈ K, b ≠ a → D b = -W b b := fun b hb hba => by simp [D, hb, hba]
  have hmul := fun {X Y : E → SignType} {b c : E} =>
    mul_eq_mul hneg hsimple hM helim (X := X) (Y := Y) (b := b) (c := c) hK
  -- the case of the element `a`
  have h1 : ∀ X ∈ 𝒞, ∀ c, a ≠ c → support X ∩ K = {a, c} → X a * X c = -(D a * D c) := by
    intro X hX c hac hXK
    have hc : c ∈ K := (hXK ▸ Set.mem_insert_of_mem a rfl : c ∈ support X ∩ K).2
    rw [hmul hX (hW c hc hac.symm) hXK (hWK c hc hac.symm), hWa c hc hac.symm, hDa,
      hDb c hc hac.symm, one_mul, one_mul, neg_neg]
  refine ⟨D, ?_, fun X hX b c hbc hXK => ?_⟩
  · ext b
    by_cases hb : b ∈ K
    · by_cases hba : b = a
      · simp [hba, hDa, ha]
      · simp [hDb b hb hba, hWb b hb hba, hb]
    · simp [D, hb]
  by_cases hba : b = a
  · subst hba
    exact h1 X hX c hbc hXK
  by_cases hca : c = a
  · subst hca
    rw [mul_comm, mul_comm (D b)]
    exact h1 X hX b hbc.symm (hXK.trans (Set.pair_comm _ _))
  have hb : b ∈ K := (hXK ▸ Set.mem_insert b {c} : b ∈ support X ∩ K).2
  have hc : c ∈ K := (hXK ▸ Set.mem_insert_of_mem b rfl : c ∈ support X ∩ K).2
  -- eliminate `a` between the two fundamental circuits
  have hbs : b ∉ support (W c) := fun h => by
    have : b ∈ ({a, c} : Set E) := hWK c hc hca ▸ (⟨h, hb⟩ : b ∈ support (W c) ∩ K)
    exact this.elim hba hbc
  have hcs : c ∉ support (W b) := fun h => by
    have : c ∈ ({a, b} : Set E) := hWK b hb hba ▸ (⟨h, hc⟩ : c ∈ support (W b) ∩ K)
    exact this.elim hca hbc.symm
  have hm : IsModularPairIn {C | M.IsCircuit C} (support (W b)) (support (-W c)) := by
    rw [support_neg_sign]
    exact isModularPairIn_of_subset_insert hB.indep ((hM _).2 ⟨_, hW b hb hba, rfl⟩)
      ((hM _).2 ⟨_, hW c hc hca, rfl⟩) (hWB b hb hba) (hWB c hc hca)
      fun h => hbs (h ▸ hWb b hb hba)
  have hWcb : W c b = 0 := notMem_support.1 hbs
  have hWbc : W b c = 0 := notMem_support.1 hcs
  obtain ⟨Z, hZ, hZa, hZb, hZs⟩ := helim (W b) (hW b hb hba) (-W c) (hneg _ (hW c hc hca)) hm a b
    (by rw [Pi.neg_apply, neg_neg, hWa b hb hba, hWa c hc hca])
    (by rw [hWa b hb hba]; decide) (by simpa [hWcb] using hWb b hb hba)
  have hZK' : support Z ∩ K ⊆ {b, c} := by
    rintro x ⟨hx, hxK⟩
    have hxa : x ≠ a := fun h => hx (h ▸ hZa)
    rcases support_subset_union hZs hx with h | h
    · have : x ∈ ({a, b} : Set E) := hWK b hb hba ▸ (⟨h, hxK⟩ : x ∈ support (W b) ∩ K)
      exact Or.inl (this.resolve_left hxa)
    · rw [support_neg_sign] at h
      have : x ∈ ({a, c} : Set E) := hWK c hc hca ▸ (⟨h, hxK⟩ : x ∈ support (W c) ∩ K)
      exact Or.inr (this.resolve_left hxa)
  have hZc : c ∈ support Z ∩ K := by
    obtain ⟨x, hx, hxb⟩ := (((hM _).2 ⟨Z, hZ, rfl⟩).isCocircuit_inter_nontrivial hK
      ⟨b, hZb, hb⟩).exists_ne b
    exact (hZK' hx).resolve_left hxb ▸ hx
  have hZK : support Z ∩ K = {b, c} :=
    hZK'.antisymm (Set.insert_subset ⟨hZb, hb⟩ (Set.singleton_subset_iff.2 hZc))
  have h2 : Z b = W b b := ((hZs b).resolve_left hZb).resolve_right fun h =>
    hZb (h.trans (by rw [Pi.neg_apply, hWcb, neg_zero]))
  have h3 : Z c = -W c c := ((hZs c).resolve_left hZc.1).resolve_left fun h =>
    hZc.1 (h.trans hWbc)
  rw [hmul hX hZ hXK hZK, h2, h3, hDb b hb hba, hDb c hc hca, neg_mul_neg, mul_neg]

/-- **Every cocircuit has a signature that is orthogonal to all circuits.** -/
private theorem exists_orth_aux (hK : M.IsCocircuit K) :
    ∃ D : E → SignType, support D = K ∧ ∀ X ∈ 𝒞, X ⟂ₛ D := by
  obtain ⟨D, hD, h2⟩ := exists_signature hneg hsimple hM helim hK
  refine ⟨D, hD, ?_⟩
  have hDK : ∀ {x}, x ∈ K → D x ≠ 0 := fun hx => (hD ▸ hx : _ ∈ support D)
  have hsupp : ∀ {X}, X ∈ 𝒞 → M.IsCircuit (support X) := fun hX => (hM _).2 ⟨_, hX, rfl⟩
  -- the products of the signs are not all nonnegative
  have key : ∀ n, ∀ X ∈ 𝒞, (support X ∩ K).ncard = n → (∀ x, 0 ≤ X x * D x) →
      ¬(support X ∩ K).Nonempty := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hX hn hpos hne
      obtain ⟨a, ha, b, hb, hab⟩ := (hsupp hX).isCocircuit_inter_nontrivial hK hne
      by_cases h3 : ∃ c ∈ support X ∩ K, c ≠ a ∧ c ≠ b
      swap
      · push Not at h3
        have hXK : support X ∩ K = {a, b} := Set.Subset.antisymm
          (fun x hx => or_iff_not_imp_left.2 (h3 x hx))
          (Set.insert_subset ha (Set.singleton_subset_iff.2 hb))
        exact sign_of_nonneg _ _ _ _ ha.1 hb.1 (hDK ha.2) (hDK hb.2) (h2 X hX a b hab hXK)
          (hpos a) (hpos b)
      obtain ⟨c, hc, hca, hcb⟩ := h3
      obtain ⟨C, hm, hCn, hCs⟩ :=
        exists_isModularPairIn_inter_ssubset (hsupp hX) hK ha hb hc hab.symm hca hcb
      obtain ⟨Y, hY, rfl⟩ := (hM C).1 hm.2.1
      -- an element with the least number of negative products
      let 𝒴 : Set (E → SignType) := {Y | Y ∈ 𝒞 ∧
        IsModularPairIn {C | M.IsCircuit C} (support X) (support Y) ∧ (support Y ∩ K).Nonempty ∧
        support Y ∩ K ⊂ support X ∩ K}
      obtain ⟨Y, ⟨hY, hm, hYn, hYs⟩, hmin⟩ := 𝒴.toFinite.exists_minimalFor
        (fun Y => {x | ¬0 ≤ Y x * D x}.ncard) _ ⟨Y, hY, hm, hCn, hCs⟩
      by_cases hYpos : ∀ x, 0 ≤ Y x * D x
      · exact ih _ (hn ▸ Set.ncard_lt_ncard hYs) Y hY rfl hYpos hYn
      push Not at hYpos
      obtain ⟨d, hd⟩ := hYpos
      have hd' : ¬0 ≤ Y d * D d := not_le.2 hd
      have hDd : D d ≠ 0 := fun h => hd' (by rw [h, mul_zero])
      have hdK : d ∈ K := hD ▸ (hDd : d ∈ support D)
      have hYd : Y d ≠ 0 := fun h => hd' (by rw [h, zero_mul])
      have hXd : X d ≠ 0 := (hYs.subset ⟨hYd, hdK⟩).1
      obtain ⟨f, hf, hfY⟩ := Set.exists_of_ssubset hYs
      have hYf : Y f = 0 := not_not.1 fun h => hfY ⟨h, hf.2⟩
      obtain ⟨Z, hZ, hZd, hZf, hZs⟩ := helim X hX Y hY hm d f
        (sign_opp _ _ _ hXd hDd (hpos d) hd') hXd (by rw [hYf, neg_zero]; exact hf.1)
      have hZK : support Z ∩ K ⊆ support X ∩ K := fun x hx =>
        (support_subset_union hZs hx.1).elim (fun h => ⟨h, hx.2⟩) fun h => hYs.subset ⟨h, hx.2⟩
      have hZX : support X ≠ support Z := fun h => (h ▸ hXd : d ∈ support Z) hZd
      have hZ𝒴 : Z ∈ 𝒴 := ⟨hZ, hm.of_subset (hsupp hZ) hZX (support_subset_union hZs),
        ⟨f, hZf, hf.2⟩, (Set.ssubset_iff_of_subset hZK).2 ⟨d, ⟨hXd, hdK⟩, fun h => h.1 hZd⟩⟩
      have hlt : {x | ¬0 ≤ Z x * D x}.ncard < {x | ¬0 ≤ Y x * D x}.ncard := by
        refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun x hx => ?_).2
          ⟨d, hd', fun h => h (by rw [hZd, zero_mul])⟩)
        rcases hZs x with h | h | h
        · exact absurd (by rw [h, zero_mul]) hx
        · exact absurd (h ▸ hpos x) hx
        · exact (h ▸ hx : ¬0 ≤ Y x * D x)
      exact hlt.not_ge (hmin hZ𝒴 hlt.le)
  intro X hX
  by_contra h
  have hone : ∀ {X : E → SignType}, (∃ x, X x * D x = 1) → (support X ∩ K).Nonempty := by
    rintro X ⟨x, hx⟩
    refine ⟨x, fun h => ?_, hD ▸ fun h => ?_⟩ <;> rw [h] at hx <;> simp at hx
  rcases exists_nonneg_of_not_orth h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ X hX rfl h1 (hone h2)
  · exact key _ (-X) (hneg X hX) rfl h1 (hone h2)

end Matroid

namespace IsModularSignedCircuitSet

/-- **Every cocircuit has a signature that is orthogonal to all elements of `𝒞`.** -/
theorem exists_orth [Finite E] (h : IsModularSignedCircuitSet 𝒞)
    (hM : ∀ C, M.IsCircuit C ↔ C ∈ support '' 𝒞) (hK : M.IsCocircuit K) :
    ∃ D : E → SignType, support D = K ∧ ∀ X ∈ 𝒞, X ⟂ₛ D :=
  exists_orth_aux h.neg_mem h.simple hM
    (by simpa only [show {C | M.IsCircuit C} = support '' 𝒞 from Set.ext hM] using h.elim) hK

/-- **Modular elimination implies elimination.** If the supports of the elements of `𝒞` are the
circuits of a matroid and oriented elimination holds between modular pairs, then `𝒞` is a set of
signed circuits. -/
theorem isSignedCircuitSet [Finite E] (h : IsModularSignedCircuitSet 𝒞) :
    IsSignedCircuitSet 𝒞 := by
  obtain ⟨M, hE, hM⟩ := h.exists_matroid
  have hdual : IsDualPair 𝒞 {D | M.IsCocircuit (support D) ∧ ∀ X ∈ 𝒞, X ⟂ₛ D} :=
    { neg_mem_left := fun hX => h.neg_mem _ hX
      neg_mem_right := fun hD => ⟨by rw [support_neg_sign]; exact hD.1, fun X hX =>
        (hD.2 X hX).neg_right⟩
      orth := fun hX hD => hD.2 _ hX
      painting := fun f A => by
        by_cases hf : f ∈ M.closure (A \ {f})
        · obtain ⟨C, hCs, hC, hfC⟩ := Matroid.exists_isCircuit_of_mem_closure hf fun h => h.2 rfl
          obtain ⟨X, hX, rfl⟩ := (hM C).1 hC
          exact Or.inl ⟨X, hX, hfC, fun g hg hgf => not_not.1 fun h =>
            (hCs h).elim hgf fun h => hg h.1⟩
        · obtain ⟨K, hK, hfK, hd⟩ := exists_isCocircuit_of_notMem_closure
            (hE ▸ Set.subset_univ _) (hE ▸ Set.mem_univ f) hf
          obtain ⟨D, rfl, hD⟩ := h.exists_orth hM hK
          exact Or.inr ⟨D, ⟨hK, hD⟩, hfK, fun g hg hgf => not_not.1 fun h =>
            Set.disjoint_left.1 hd ⟨hg, hgf⟩ h⟩ }
  have h0 : 0 ∉ 𝒞 := fun h0 => ((hM _).2 ⟨0, h0, rfl⟩).nonempty.ne_empty support_zero
  rw [← hdual.circuits_toOrientedMatroid h0 fun {X Y} hX hY hXY => ?_]
  · exact OrientedMatroid.isSignedCircuitSet_circuits _
  · exact h.simple Y hY X hX (((hM _).2 ⟨Y, hY, rfl⟩).eq_of_subset_isCircuit
      ((hM _).2 ⟨X, hX, rfl⟩) fun x hx hx' => hx (hXY hx')).symm

end IsModularSignedCircuitSet

/-! ### The equivalences -/

/-- Signed circuits have the oriented elimination property for all pairs. -/
theorem IsSignedCircuitSet.hasOrientedElimination [Finite E] (h : IsSignedCircuitSet 𝒞)
    (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞) : HasOrientedElimination 𝒞 X Y := by
  intro e f he he0 hf
  have hes : e ∈ sep X Y := ⟨he0, he⟩
  have hfs : f ∉ sep X Y := fun h => hf h.2
  by_cases hXf : X f = 0
  · have hYf : Y f ≠ 0 := fun h => hf (by rw [hXf, h, neg_zero])
    obtain ⟨Z, hZ, h1, h2, h3⟩ := h.strongElim.elim hY hX (mem_sep_comm.1 hes)
      (fun h => hfs (mem_sep_comm.1 h)) hYf
    exact ⟨Z, hZ, h1, h2 ▸ hYf, fun g => (h3 g).imp_right Or.symm⟩
  · obtain ⟨Z, hZ, h1, h2, h3⟩ := h.strongElim.elim hX hY hes hfs hXf
    exact ⟨Z, hZ, h1, h2 ▸ hXf, h3⟩

theorem IsSignedCircuitSet.eq_or_eq_neg_of_support_subset (h : IsSignedCircuitSet 𝒞) (hX : X ∈ 𝒞)
    (hY : Y ∈ 𝒞) (hsub : support Y ⊆ support X) : X = Y ∨ X = -Y := by
  rcases h.eq_or_eq_neg hX hY fun x hx => not_not.1 fun h => hsub h hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg X).symm

/-- The supports of the elements of a set of signed circuits are incomparable. -/
theorem IsSignedCircuitSet.isAntichain_support (h : IsSignedCircuitSet 𝒞) :
    IsAntichain (· ⊆ ·) (support '' 𝒞) := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne hsub
  rcases h.eq_or_eq_neg_of_support_subset hY hX hsub with rfl | rfl
  · exact hne rfl
  · exact hne (support_neg_sign X).symm

/-- Oriented elimination gives elimination for the supports. -/
private theorem hasElimination_of_hasOrientedElimination (hneg : ∀ X ∈ 𝒞, -X ∈ 𝒞)
    (hY : Y ∈ 𝒞) (hne : support X ≠ support Y) (he : e ∈ support X ∩ support Y)
    (h : ∀ Y' ∈ 𝒞, support Y' = support Y → HasOrientedElimination 𝒞 X Y') :
    ∃ C ∈ support '' 𝒞, C ⊆ (support X ∪ support Y) \ {e} := by
  -- one of `Y` and `-Y` is opposite to `X` at `e`
  obtain ⟨Y', hY', hs, he'⟩ : ∃ Y' ∈ 𝒞, support Y' = support Y ∧ X e = -Y' e := by
    rcases sign_eq_or _ _ he.1 he.2 with h | h
    · exact ⟨-Y, hneg Y hY, support_neg_sign Y, by rw [Pi.neg_apply, neg_neg, h]⟩
    · exact ⟨Y, hY, rfl, h⟩
  have h' := h Y' hY' hs
  rw [← hs] at hne ⊢
  obtain ⟨f, hf⟩ : ∃ f, X f ≠ -Y' f := by
    by_contra! h
    exact hne ((congrArg support (funext h : X = -Y')).trans (support_neg_sign Y'))
  obtain ⟨Z, hZ, hZe, -, hZs⟩ := h' e f he' he.1 hf
  exact ⟨_, ⟨Z, hZ, rfl⟩, Set.subset_sdiff_singleton (support_subset_union hZs) fun h => h hZe⟩

/-- **Signed circuits by modular elimination.** Let `𝒞` be a symmetric set of nonzero sign vectors
on a finite set such that no support contains another one and such that elements with the same
support agree up to sign. Then `𝒞` is the set of signed circuits of an oriented matroid if and only
if the oriented elimination property holds for all `X, Y ∈ 𝒞` whose supports are a modular pair in
the family of the supports. Corollary 2 of arXiv:1002.2357. -/
theorem isSignedCircuitSet_iff_modular [Finite E] (h0 : 0 ∉ 𝒞) (hneg : ∀ X ∈ 𝒞, -X ∈ 𝒞)
    (hsimple : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, support Y = support X → X = Y ∨ X = -Y)
    (hinc : IsAntichain (· ⊆ ·) (support '' 𝒞)) :
    IsSignedCircuitSet 𝒞 ↔ ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞,
      IsModularPairIn (support '' 𝒞) (support X) (support Y) → HasOrientedElimination 𝒞 X Y := by
  refine ⟨fun h X hX Y hY _ => h.hasOrientedElimination hX hY, fun h => ?_⟩
  refine IsModularSignedCircuitSet.isSignedCircuitSet ⟨hneg, hsimple, ?_, h⟩
  refine (exists_matroid_isCircuit_iff Set.finite_univ (fun _ _ => Set.subset_univ _) ?_ hinc).2 ?_
  · rintro ⟨X, hX, hX0⟩
    exact h0 (support_eq_empty_iff.1 hX0 ▸ hX)
  · intro A B hAB e he
    obtain ⟨X, hX, rfl⟩ := hAB.1
    obtain ⟨Y, hY, rfl⟩ := hAB.2.1
    exact hasElimination_of_hasOrientedElimination hneg hY hAB.ne he fun Y' hY' hs =>
      h X hX Y' hY' (hs ▸ hAB)

/-- **The definition by modular elimination is equivalent to the usual one**, in which elimination
is required for all pairs. -/
theorem isModularSignedCircuitSet_iff [Finite E] :
    IsModularSignedCircuitSet 𝒞 ↔ IsSignedCircuitSet 𝒞 := by
  refine ⟨fun h => h.isSignedCircuitSet, fun h => ?_⟩
  refine ⟨fun X hX => h.neg_mem hX, fun X hX Y hY hXY =>
    h.eq_or_eq_neg_of_support_subset hX hY hXY.subset, ?_,
    fun X hX Y hY _ => h.hasOrientedElimination hX hY⟩
  refine (exists_matroid_isCircuit_iff Set.finite_univ (fun _ _ => Set.subset_univ _) ?_
    h.isAntichain_support).2 ?_
  · rintro ⟨X, hX, hX0⟩
    exact h.zero_notMem (support_eq_empty_iff.1 hX0 ▸ hX)
  · intro A B hAB e he
    obtain ⟨X, hX, rfl⟩ := hAB.1
    obtain ⟨Y, hY, rfl⟩ := hAB.2.1
    exact hasElimination_of_hasOrientedElimination (fun X hX => h.neg_mem hX) hY hAB.ne he
      fun Y' hY' _ => h.hasOrientedElimination hX hY'

/-- **The circuits of oriented matroids by modular elimination.** Under the assumptions of
`isSignedCircuitSet_iff_modular` there is an oriented matroid with the set of signed circuits `𝒞` if
and only if the oriented elimination property holds between modular pairs. Corollary 2 of
arXiv:1002.2357. -/
theorem exists_circuits_eq_iff_modular [Finite E] (h0 : 0 ∉ 𝒞) (hneg : ∀ X ∈ 𝒞, -X ∈ 𝒞)
    (hsimple : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, support Y = support X → X = Y ∨ X = -Y)
    (hinc : IsAntichain (· ⊆ ·) (support '' 𝒞)) :
    (∃ M : OrientedMatroid E, M.circuits = 𝒞) ↔ ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞,
      IsModularPairIn (support '' 𝒞) (support X) (support Y) → HasOrientedElimination 𝒞 X Y := by
  rw [← isSignedCircuitSet_iff_modular h0 hneg hsimple hinc]
  exact ⟨fun ⟨M, hM⟩ => hM ▸ M.isSignedCircuitSet_circuits, fun h =>
    ⟨.ofCircuits 𝒞 h, OrientedMatroid.circuits_ofCircuits h⟩⟩

end TopComb
