module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Int
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Integral groups from the coefficient sequence and the transfer

The algebra of Exercise III.3 of Bredon, *Introduction to Compact Transformation Groups* (p. 167).
Let `A` be the `i`-th integral homology or cohomology group of an orbit space `K/G`, `G` of prime
order `p`, and `Z ≅ ℤᵃ` that of `K`. The transfer and the projection are maps `t : A → Z` and
`π : Z → A` with `π t = p`. So the kernel of `t` is the `p`-torsion `A[p]`, and
`A ≅ (ℤ/p)ᵗ × ℤᶜ` with `c ≤ a`, once `A[p]` is finite. The orders of the groups with coefficients
`ℤ_p` give relations between these numbers by the coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0`, and
for a sphere `K` these relations determine them.

* `Cech.IsMixedGroup p A t c`: `A ≅ (ℤ/p)ᵗ × ℤᶜ`; `Cech.exists_isMixedGroup_of_transfer`.
* `Cech.IsMixedGroup.card_eq`: the order of a group `B` in an exact sequence `A → A → B → A' → A'`
  whose outer maps are the multiplications by `p`.
* `Cech.quotientSphereBetti`: the ranks of `H_i(K/G; ℤ_p)` for a sphere `K`;
  `Cech.isMixedGroup_of_homology_sequence` and `Cech.isMixedGroup_of_cohomology_sequence`: the
  integral groups of the orbit space of a sphere.
* `Cech.quotientSphere_homology_groups_of_even`, `Cech.quotientSphere_homology_groups_of_odd`,
  `Cech.quotientSphere_cohomology_groups_of_even`, `Cech.quotientSphere_cohomology_groups_of_odd`:
  the lists of these groups for `n − r` even and odd, `r = s − 1`.
* `Cech.le_of_transfer_comp_eq` and `Cech.eq_self_of_comp_transfer_eq`: the action on `Z` is
  trivial if and only if `c = a`.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech

section Mixed

variable (p : ℕ) (A : Type*) [AddCommGroup A] (t c : ℕ)

/-- **`A ≅ (ℤ/p)ᵗ × ℤᶜ`** as an abelian group. -/
def IsMixedGroup : Prop :=
  Nonempty (A ≃+ (Fin t → ZMod p) × (Fin c → ℤ))

variable {p A t c}

theorem isMixedGroup_congr {A' : Type*} [AddCommGroup A'] (e : A ≃+ A') (h : IsMixedGroup p A t c) :
    IsMixedGroup p A' t c :=
  h.elim fun f => ⟨e.symm.trans f⟩

theorem IsMixedGroup.subsingleton (h : IsMixedGroup p A 0 0) : Subsingleton A :=
  h.elim fun e => e.toEquiv.subsingleton

theorem IsMixedGroup.nonempty_zmod (h : IsMixedGroup p A 1 0) : Nonempty (A ≃+ ZMod p) :=
  h.elim fun e => ⟨e.trans (AddEquiv.prodUnique.trans (AddEquiv.piUnique fun _ => ZMod p))⟩

theorem IsMixedGroup.nonempty_int (h : IsMixedGroup p A 0 1) : Nonempty (A ≃+ ℤ) :=
  h.elim fun e => ⟨e.trans (AddEquiv.uniqueProd.trans (AddEquiv.piUnique fun _ => ℤ))⟩

theorem IsMixedGroup.nonempty_free (h : IsMixedGroup p A 0 c) : Nonempty (A ≃+ (Fin c → ℤ)) :=
  h.elim fun e => ⟨e.trans AddEquiv.uniqueProd⟩

variable [Fact p.Prime]

/-- A finite module over `ℤ/p` is a power of `ℤ/p`. -/
theorem exists_addEquiv_zmod_of_module [Finite A] [Module (ZMod p) A] :
    ∃ t, Nonempty (A ≃+ (Fin t → ZMod p)) := by
  have : Module.Finite (ZMod p) A := Module.Finite.of_finite
  exact ⟨_, ⟨(Module.finBasis (ZMod p) A).equivFun.toAddEquiv⟩⟩

/-- A finite abelian group killed by `p` is a power of `ℤ/p`. -/
theorem exists_addEquiv_zmod_of_nsmul_eq_zero [Finite A] (h : ∀ x : A, p • x = 0) :
    ∃ t, Nonempty (A ≃+ (Fin t → ZMod p)) :=
  @exists_addEquiv_zmod_of_module p A _ _ _ (AddCommGroup.zmodModule h)

/-- **The group of an orbit space from the transfer**: if `t : A → Z` and `π : Z → A` satisfy
`π t = p`, `Z ≅ ℤᵃ`, and the `p`-torsion of `A` is finite, then `A ≅ (ℤ/p)ᵗ × ℤᶜ` with `c ≤ a`:
the kernel of `t` is the `p`-torsion, and its image is free. -/
theorem exists_isMixedGroup_of_transfer {Z : Type*} [AddCommGroup Z] {a : ℕ}
    (e : Z ≃+ (Fin a → ℤ)) (tr : A →+ Z) (π : Z →+ A) (h : ∀ x, π (tr x) = p • x)
    (hfin : Finite {x : A // p • x = 0}) : ∃ t c, c ≤ a ∧ IsMixedGroup p A t c := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  let f : A →ₗ[ℤ] (Fin a → ℤ) := (e.toAddMonoidHom.comp tr).toIntLinearMap
  have hker : ∀ x, f x = 0 ↔ p • x = 0 := fun x => by
    have hfx : f x = 0 ↔ tr x = 0 := (EmbeddingLike.map_eq_zero_iff (f := e) (x := tr x))
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [← h x, hfx.1 hx, map_zero]
    · have h1 : p • f x = 0 := by rw [← map_nsmul, hx, map_zero]
      exact (smul_eq_zero.1 h1).resolve_left hp0
  let P := LinearMap.range f
  have hPfree : Module.Free ℤ P := inferInstance
  have hPfin : Module.Finite ℤ P := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hex : Function.Exact (LinearMap.ker f.rangeRestrict).subtype f.rangeRestrict :=
    LinearMap.exact_subtype_ker_map _
  let E := (hex.splitSurjectiveEquiv (Submodule.subtype_injective _) ⟨s, hs⟩).1
  have hkerT : ∀ x : LinearMap.ker f.rangeRestrict, p • x = 0 := fun x => by
    have hx : f x = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 x.2)
    exact Subtype.ext ((hker x).1 hx)
  have : Finite (LinearMap.ker f.rangeRestrict) := Finite.of_injective
    (fun x => (⟨x, congrArg Subtype.val (hkerT x)⟩ : {x : A // p • x = 0}))
    fun x y hxy => Subtype.ext (congrArg (fun z : {x : A // p • x = 0} => (z : A)) hxy)
  obtain ⟨t, ⟨eT⟩⟩ := exists_addEquiv_zmod_of_nsmul_eq_zero hkerT
  refine ⟨t, Module.finrank ℤ P, ?_, ⟨E.toAddEquiv.trans
    (eT.prodCongr (Module.finBasis ℤ P).equivFun.toAddEquiv)⟩⟩
  exact (Submodule.finrank_le P).trans (Module.finrank_fin_fun ℤ).le

/-- The `p`-torsion of `(ℤ/p)ᵗ × ℤᶜ` has order `pᵗ`. -/
theorem IsMixedGroup.card_torsion (h : IsMixedGroup p A t c) :
    Nat.card {x : A // p • x = 0} = p ^ t := by
  obtain ⟨e⟩ := h
  have hp0 := (Fact.out : p.Prime).ne_zero
  have key : ∀ x : A, p • x = 0 ↔ (e x).2 = 0 := fun x => by
    rw [← EmbeddingLike.map_eq_zero_iff (f := e), map_nsmul, Prod.ext_iff]
    refine ⟨fun hx => (smul_eq_zero.1 hx.2).resolve_left hp0, fun hx => ⟨funext fun j => ?_, ?_⟩⟩
    · change p • (e x).1 j = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change p • (e x).2 = 0
      rw [hx, smul_zero]
  let E : {x : A // p • x = 0} ≃ (Fin t → ZMod p) :=
    { toFun := fun x => (e x).1
      invFun := fun y => ⟨e.symm (y, 0), (key _).2 (by rw [e.apply_symm_apply])⟩
      left_inv := fun x => Subtype.ext (e.injective (by
        rw [e.apply_symm_apply]
        exact Prod.ext rfl ((key x).1 x.2).symm))
      right_inv := fun y => by
        change (e (e.symm (y, 0))).1 = y
        rw [e.apply_symm_apply] }
  rw [Nat.card_congr E, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- **The image of `(ℤ/p)ᵗ × ℤᶜ` under a map with kernel `pA` has order `pᵗ⁺ᶜ`.** -/
theorem IsMixedGroup.card_range (h : IsMixedGroup p A t c) {B : Type*} [AddCommGroup B]
    (ρ : A →+ B) (hρ : ∀ x, ρ x = 0 ↔ ∃ y, p • y = x) : Nat.card ρ.range = p ^ (t + c) := by
  obtain ⟨e⟩ := h
  have hp0 := (Fact.out : p.Prime).ne_zero
  let q : A →+ (Fin t → ZMod p) × (Fin c → ZMod p) :=
    ((AddMonoidHom.id _).prodMap ((Int.castAddHom (ZMod p)).compLeft (Fin c))).comp
      e.toAddMonoidHom
  have hq : Function.Surjective q := fun w =>
    ⟨e.symm (w.1, fun j => ((w.2 j).val : ℤ)), Prod.ext
      (by
        change (e (e.symm (w.1, fun j => ((w.2 j).val : ℤ)))).1 = w.1
        rw [e.apply_symm_apply]) (funext fun j => by
        change (((e (e.symm (w.1, fun j => ((w.2 j).val : ℤ)))).2 j : ℤ) : ZMod p) = w.2 j
        rw [e.apply_symm_apply]
        simp)⟩
  have hker : ρ.ker = q.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hρ]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_nsmul]
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · change p • (q y).1 j = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · change p • (q y).2 j = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · intro hx
      have h1 : (e x).1 = 0 := congrArg Prod.fst hx
      have hdvd : ∀ j, (p : ℤ) ∣ (e x).2 j := fun j =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (congrArg Prod.snd hx) j)
      refine ⟨e.symm (0, fun j => (e x).2 j / p), e.injective ?_⟩
      rw [map_nsmul, e.apply_symm_apply]
      refine Prod.ext ?_ (funext fun j => ?_)
      · change p • (0 : Fin t → ZMod p) = (e x).1
        rw [h1, smul_zero]
      · change p • ((e x).2 j / p) = (e x).2 j
        rw [nsmul_eq_mul]
        exact Int.mul_ediv_cancel' (hdvd j)
  have E := (QuotientAddGroup.quotientKerEquivRange ρ).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq))
  rw [Nat.card_congr E.toEquiv, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin, Nat.card_fin, pow_add]

/-- **The order of a group of the coefficient sequence**: if `A → A → B → A' → A'` is exact, the
outer maps being the multiplications by `p`, and `A ≅ (ℤ/p)ᵗ × ℤᶜ`, `A' ≅ (ℤ/p)ᵗ' × ℤᶜ'`, then `B`
has order `pᵗ⁺ᶜ⁺ᵗ'`. -/
theorem IsMixedGroup.card_eq {A' : Type*} [AddCommGroup A'] {t' c' : ℕ}
    (h : IsMixedGroup p A t c) (h' : IsMixedGroup p A' t' c') {B : Type*} [AddCommGroup B]
    (ρ : A →+ B) (β : B →+ A') (hρ : ∀ x, ρ x = 0 ↔ ∃ y, p • y = x)
    (hβ : ∀ y, β y = 0 ↔ ∃ x, ρ x = y) (hA' : ∀ x, p • x = 0 ↔ ∃ y, β y = x) :
    Nat.card B = p ^ (t + c + t') := by
  have h1 : Nat.card β.ker = p ^ (t + c) := by
    rw [← h.card_range ρ hρ]
    congr 2
    ext y
    exact hβ y
  have h2 : Nat.card β.range = p ^ t' := by
    rw [← h'.card_torsion]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (hA' x).symm)
  rw [β.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange β).toEquiv, h1, h2, ← pow_add, add_comm]

omit [Fact p.Prime] in
/-- The `p`-torsion is finite if it is an image of a finite group. -/
theorem finite_torsion_of_exact {B : Type*} [AddCommGroup B] [Finite B] (β : B →+ A)
    (hA : ∀ x, p • x = 0 ↔ ∃ y, β y = x) : Finite {x : A // p • x = 0} :=
  Finite.of_surjective (fun y => (⟨β y, (hA _).2 ⟨y, rfl⟩⟩ : {x : A // p • x = 0}))
    fun x => ((hA x).1 x.2).imp fun _ hy => Subtype.ext hy

end Mixed

section Sphere

/-- **The rank of the `i`-th group of an `n`-sphere**: `1` for `i = 0` and `i = n`, and `2` for
`i = n = 0`. -/
def sphereBetti (n i : ℕ) : ℕ :=
  (if i = 0 then 1 else 0) + (if i = n then 1 else 0)

/-- **The rank of `H_i(K/G; ℤ_p)`** for an `n`-sphere `K` whose fixed set is a sphere of dimension
`s − 1`, `s ≤ n + 1` (`s = 0` for the empty fixed set): `1` for `i = 0` and for `s + 1 ≤ i ≤ n`,
and that of an `n`-sphere if `s = n + 1`. -/
def quotientSphereBetti (n s i : ℕ) : ℕ :=
  (if i = 0 then 1 else 0) + (if s + 1 ≤ i ∧ i ≤ n then 1 else 0) +
    (if i = n ∧ s = n + 1 then 1 else 0)

/-- The ranks for the empty fixed set: `1` for `0 ≤ i ≤ n`. -/
theorem quotientSphereBetti_zero (n i : ℕ) :
    quotientSphereBetti n 0 i = if i ≤ n then 1 else 0 := by
  rw [quotientSphereBetti, ite_eq_right (c := i = n ∧ 0 = n + 1) (by omega), add_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (Nat.zero_le _)]
  · rw [ite_eq_right hi.ne', zero_add]
    exact ite_congr (propext ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩) (fun _ => rfl) fun _ => rfl

/-- The ranks for a fixed set of dimension `r < n`: `1` for `i = 0` and for `r + 2 ≤ i ≤ n`. -/
theorem quotientSphereBetti_succ {n r : ℕ} (hr : r < n) (i : ℕ) :
    quotientSphereBetti n (r + 1) i = if i = 0 ∨ (r + 2 ≤ i ∧ i ≤ n) then 1 else 0 := by
  unfold quotientSphereBetti
  split_ifs <;> omega

/-- **The free rank of the integral group in degree `i`** of the orbit space `K/G` of an
`n`-sphere with fixed set a sphere of dimension `s − 1`: `1` for `i = 0`, and for `i = n` if
`n − s + 1` is even. -/
def quotientSphereFree (n s i : ℕ) : ℕ :=
  (if i = 0 then 1 else 0) + (if i = n ∧ Odd (n + s) then 1 else 0)

/-- **The torsion rank of `H_i(K/G; ℤ)`**: `1` for `i = s + 1, s + 3, …` below `n`. -/
def quotientSphereTorsion (n s i : ℕ) : ℕ :=
  if s + 1 ≤ i ∧ i < n ∧ Odd (i + s) then 1 else 0

/-- **The torsion rank of `Hⁱ(K/G; ℤ)`**: `1` for `i = s + 2, s + 4, …` up to `n`. -/
def quotientSphereCotorsion (n s i : ℕ) : ℕ :=
  if s + 2 ≤ i ∧ i ≤ n ∧ Even (i + s) then 1 else 0

/-- The numbers of the homology groups of the orbit space of a sphere. -/
theorem eq_quotientSphere_homology {n s : ℕ} (hs : s ≤ n + 1) {t c : ℕ → ℕ}
    (hc : ∀ i, c i ≤ sphereBetti n i) (hc0 : 1 ≤ c 0)
    (h0 : t 0 + c 0 = quotientSphereBetti n s 0)
    (h : ∀ i, t (i + 1) + c (i + 1) + t i = quotientSphereBetti n s (i + 1)) (i : ℕ) :
    t i = quotientSphereTorsion n s i ∧ c i = quotientSphereFree n s i := by
  have hodd : ∀ k, Odd (k + 1 + s) ↔ ¬ Odd (k + s) := fun k => by
    rw [show k + 1 + s = k + s + 1 by ring, Nat.odd_add_one]
  have hc' : ∀ j, c (j + 1) ≤ if j + 1 = n then 1 else 0 := fun j => by
    simpa [sphereBetti] using hc (j + 1)
  have hlow : ∀ j, j < n → t j = quotientSphereTorsion n s j ∧ c j = quotientSphereFree n s j := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hn : ¬ (0 = n) := by omega
      simp only [quotientSphereBetti, quotientSphereTorsion, quotientSphereFree] at h0 ⊢
      simp [hn] at h0 ⊢
      omega
    | succ k ih =>
      intro hj
      have hk := (ih (by omega)).1
      have h1 := h k
      have h2 := hc' k
      have hn : ¬ (k + 1 = n) := by omega
      simp only [quotientSphereBetti, quotientSphereTorsion, quotientSphereFree] at hk h1 ⊢
      rw [ite_eq_right hn] at h2
      simp only [hn, false_and, ite_false, Nat.succ_ne_zero, hodd k] at h1 ⊢
      by_cases hko : Odd (k + s)
      · have hks : k ≠ s := fun h' => by
          rw [h'] at hko
          obtain ⟨m, hm⟩ := hko
          omega
        simp only [hko, not_true, and_false, ite_false, and_true] at hk ⊢
        split_ifs at hk h1 <;> omega
      · simp only [hko, not_false_iff, and_false, ite_false, and_true] at hk ⊢
        by_cases hks : k = s
        · subst hks
          split_ifs at hk h1 ⊢ <;> omega
        · split_ifs at hk h1 ⊢ <;> omega
  have hhigh : ∀ j, n < j → t j = 0 ∧ c j = 0 := fun j hj => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h1 := h k
    simp only [quotientSphereBetti] at h1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h1
    omega
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact hlow i hi
  · have ht : t i = 0 := by
      have h1 := h i
      simp only [quotientSphereBetti] at h1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h1
      omega
    refine ⟨ht.trans (ite_eq_right (by omega)).symm, ?_⟩
    rcases i with _ | k
    · simp only [quotientSphereBetti, quotientSphereFree, ht] at h0 ⊢
      have : Odd (0 + s) ↔ s = 1 := by
        rw [zero_add]
        exact ⟨fun hs' => by obtain ⟨m, hm⟩ := hs'; omega, fun hs' => hs' ▸ odd_one⟩
      simp only [this]
      split_ifs at h0 ⊢ <;> omega
    · have hk := (hlow k (by omega)).1
      have h1 := h k
      simp only [quotientSphereBetti, quotientSphereTorsion, quotientSphereFree, ht, hodd k]
        at hk h1 ⊢
      by_cases hko : Odd (k + s)
      · have hsk : s ≠ k + 1 + 1 := fun h' => by
          rw [h'] at hko
          obtain ⟨m, hm⟩ := hko
          omega
        have hsk' : s ≠ k := fun h' => by
          rw [h'] at hko
          obtain ⟨m, hm⟩ := hko
          omega
        simp only [hko, not_true, and_false, ite_false, and_true, true_and] at hk h1 ⊢
        split_ifs at hk h1 ⊢ <;> omega
      · have hsk : s ≠ k + 1 := fun h' => hko (by rw [h']; exact ⟨k, by ring⟩)
        simp only [hko, not_false_iff, and_false, ite_false, and_true, true_and] at hk h1 ⊢
        split_ifs at hk h1 ⊢ <;> omega
  · have h1 := hhigh i hi
    simp only [quotientSphereTorsion, quotientSphereFree]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h1

/-- The numbers of the cohomology groups of the orbit space of a sphere. -/
theorem eq_quotientSphere_cohomology {n s : ℕ} (hs : s ≤ n + 1) {t c : ℕ → ℕ}
    (hc : ∀ i, c i ≤ sphereBetti n i) (hc0 : 1 ≤ c 0) (ht0 : t 0 = 0)
    (h : ∀ i, t i + c i + t (i + 1) = quotientSphereBetti n s i) (i : ℕ) :
    t i = quotientSphereCotorsion n s i ∧ c i = quotientSphereFree n s i := by
  have heven : ∀ k, Even (k + 1 + s) ↔ ¬ Even (k + s) := fun k => by
    rw [show k + 1 + s = k + s + 1 by ring, Nat.even_add_one]
  have hc' : ∀ j, j ≠ 0 → c j ≤ if j = n then 1 else 0 := fun j hj => by
    simpa [sphereBetti, hj] using hc j
  have ht : ∀ j, j ≤ n → t j = quotientSphereCotorsion n s j := by
    intro j
    induction j with
    | zero => exact fun _ => ht0.trans (ite_eq_right (by omega)).symm
    | succ k ih =>
      intro hj
      have hk := ih (by omega)
      have h1 := h k
      simp only [quotientSphereBetti, quotientSphereCotorsion, heven k] at hk h1 ⊢
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [ite_eq_right (by omega)]
        simp only [ite_true] at h1
        split_ifs at h1 <;> omega
      · have h2 := hc' k (by omega)
        rw [ite_eq_right (by omega)] at h2
        by_cases hke : Even (k + s)
        · simp only [hke, not_true, and_false, ite_false, and_true] at hk ⊢
          have hks : k ≠ s + 1 := fun h' => by
            rw [h'] at hke
            obtain ⟨m, hm⟩ := hke
            omega
          split_ifs at hk h1 <;> omega
        · simp only [hke, not_false_iff, and_false, ite_false, and_true] at hk ⊢
          split_ifs at hk h1 ⊢ <;> omega
  have hhigh : ∀ j, n < j → t j = 0 ∧ c j = 0 := fun j hj => by
    have h1 := h j
    simp only [quotientSphereBetti] at h1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h1
    omega
  rcases lt_trichotomy i n with hi | rfl | hi
  · refine ⟨ht i hi.le, ?_⟩
    simp only [quotientSphereFree]
    rw [ite_eq_right (c := i = n ∧ Odd (n + s)) (fun h' => hi.ne h'.1), add_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := hc 0
      simp only [sphereBetti, ite_true] at this ⊢
      rw [ite_eq_right (by omega)] at this
      omega
    · have := hc' i (by omega)
      rw [ite_eq_right (by omega)] at this
      rw [ite_eq_right (by omega)]
      omega
  · refine ⟨ht i le_rfl, ?_⟩
    have h0 := ht i le_rfl
    have h1 := h i
    rw [(hhigh (i + 1) (by omega)).1] at h1
    simp only [quotientSphereBetti, quotientSphereCotorsion, quotientSphereFree, true_and,
      ← Nat.not_even_iff_odd] at h0 h1 ⊢
    by_cases hie : Even (i + s)
    · have his : s ≠ i + 1 := fun h' => by
        rw [h'] at hie
        obtain ⟨m, hm⟩ := hie
        omega
      have his' : i ≠ s + 1 := fun h' => by
        rw [h'] at hie
        obtain ⟨m, hm⟩ := hie
        omega
      simp only [hie, not_true, and_true, ite_false] at h0 ⊢
      split_ifs at h0 h1 ⊢ <;> omega
    · have his : s ≠ i := fun h' => hie (by rw [h']; exact ⟨i, rfl⟩)
      simp only [hie, not_false_iff, and_false, ite_false, ite_true] at h0 ⊢
      split_ifs at h0 h1 ⊢ <;> omega
  · have h1 := hhigh i hi
    simp only [quotientSphereCotorsion, quotientSphereFree]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h1

variable {p : ℕ} [Fact p.Prime] {A Z B : ℕ → Type*} [∀ i, AddCommGroup (A i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (B i)] {n s : ℕ}

/-- **The integral homology of the orbit space of a sphere**: let `Aᵢ`, `Zᵢ` and `Bᵢ` stand for
`H_i(K/G; ℤ)`, `H_i(K; ℤ)` and `H_i(K/G; ℤ_p)`, with the coefficient sequence, the transfer and the
projection. If `K` is an integral homology `n`-sphere and `Bᵢ` has the order given by
`Cech.quotientSphereBetti`, then `Aᵢ ≅ (ℤ/p)ᵗ × ℤᶜ` with `t = Cech.quotientSphereTorsion n s i` and
`c = Cech.quotientSphereFree n s i`. -/
theorem isMixedGroup_of_homology_sequence (hs : s ≤ n + 1) (ρ : ∀ i, A i →+ B i)
    (β : ∀ i, B (i + 1) →+ A i) (hρ : ∀ i x, ρ i x = 0 ↔ ∃ y, p • y = x)
    (hβ : ∀ i y, β i y = 0 ↔ ∃ x, ρ (i + 1) x = y) (hA : ∀ i x, p • x = 0 ↔ ∃ y, β i y = x)
    (hρ0 : Function.Surjective (ρ 0)) (hB : ∀ i, Nat.card (B i) = p ^ quotientSphereBetti n s i)
    (hZ : ∀ i, Nonempty (Z i ≃+ (Fin (sphereBetti n i) → ℤ))) (tr : ∀ i, A i →+ Z i)
    (π : ∀ i, Z i →+ A i) (hπ : ∀ i x, π i (tr i x) = p • x) (hne : ∃ x : A 0, p • x ≠ 0)
    (i : ℕ) : IsMixedGroup p (A i) (quotientSphereTorsion n s i) (quotientSphereFree n s i) := by
  have hp := (Fact.out : p.Prime)
  have hfin : ∀ i, Finite (B i) := fun i => Nat.finite_of_card_ne_zero (by
    rw [hB]; exact pow_ne_zero _ hp.ne_zero)
  have key := fun i => exists_isMixedGroup_of_transfer (hZ i).some (tr i) (π i) (hπ i)
    (finite_torsion_of_exact (β i) (hA i))
  choose t c hc hm using key
  have h0 : t 0 + c 0 = quotientSphereBetti n s 0 := by
    refine Nat.pow_right_injective hp.two_le ?_
    change p ^ _ = p ^ _
    rw [← hB, ← (hm 0).card_range (ρ 0) (hρ 0), AddMonoidHom.range_eq_top.2 hρ0,
      AddSubgroup.card_top]
  have h1 : ∀ i, t (i + 1) + c (i + 1) + t i = quotientSphereBetti n s (i + 1) := fun i => by
    refine Nat.pow_right_injective hp.two_le ?_
    change p ^ _ = p ^ _
    rw [← hB]
    exact ((hm (i + 1)).card_eq (hm i) (ρ (i + 1)) (β i) (hρ _) (hβ i) (hA i)).symm
  have hc0 : 1 ≤ c 0 := by
    by_contra h'
    obtain ⟨x, hx⟩ := hne
    have hc0 : c 0 = 0 := by omega
    obtain ⟨e⟩ := hm 0
    refine hx (e.injective ?_)
    rw [map_nsmul, map_zero]
    refine Prod.ext (funext fun j => ?_) (funext fun j => (Fin.cast hc0 j).elim0)
    change p • (e x).1 j = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨h2, h3⟩ := eq_quotientSphere_homology hs hc hc0 h0 h1 i
  rw [← h2, ← h3]
  exact hm i

/-- **The integral cohomology of the orbit space of a sphere**: let `Aᵢ`, `Zᵢ` and `Bᵢ` stand for
`Hⁱ(K/G; ℤ)`, `Hⁱ(K; ℤ)` and `Hⁱ(K/G; ℤ_p)`, with the coefficient sequence, the projection and the
transfer. If `K` is an integral cohomology `n`-sphere and `Bᵢ` has the order given by
`Cech.quotientSphereBetti`, then `Aᵢ ≅ (ℤ/p)ᵗ × ℤᶜ` with `t = Cech.quotientSphereCotorsion n s i`
and `c = Cech.quotientSphereFree n s i`. -/
theorem isMixedGroup_of_cohomology_sequence (hs : s ≤ n + 1) (ρ : ∀ i, A i →+ B i)
    (β : ∀ i, B i →+ A (i + 1)) (hρ : ∀ i x, ρ i x = 0 ↔ ∃ y, p • y = x)
    (hβ : ∀ i y, β i y = 0 ↔ ∃ x, ρ i x = y) (hA : ∀ i x, p • x = 0 ↔ ∃ y, β i y = x)
    (hA0 : ∀ x : A 0, p • x = 0 → x = 0) (hB : ∀ i, Nat.card (B i) = p ^ quotientSphereBetti n s i)
    (hZ : ∀ i, Nonempty (Z i ≃+ (Fin (sphereBetti n i) → ℤ))) (tr : ∀ i, A i →+ Z i)
    (π : ∀ i, Z i →+ A i) (hπ : ∀ i x, π i (tr i x) = p • x) (hne : ∃ x : A 0, x ≠ 0)
    (i : ℕ) : IsMixedGroup p (A i) (quotientSphereCotorsion n s i) (quotientSphereFree n s i) := by
  have hp := (Fact.out : p.Prime)
  have hfin : ∀ i, Finite (B i) := fun i => Nat.finite_of_card_ne_zero (by
    rw [hB]; exact pow_ne_zero _ hp.ne_zero)
  have hT : ∀ i, Finite {x : A i // p • x = 0} := fun i => by
    rcases i with _ | i
    · exact @Finite.of_subsingleton _ ⟨fun x y => Subtype.ext
        ((hA0 x x.2).trans (hA0 y y.2).symm)⟩
    · exact finite_torsion_of_exact (β i) (hA i)
  have key := fun i => exists_isMixedGroup_of_transfer (hZ i).some (tr i) (π i) (hπ i) (hT i)
  choose t c hc hm using key
  have ht0 : t 0 = 0 := by
    have h := (hm 0).card_torsion
    have : Subsingleton {x : A 0 // p • x = 0} := ⟨fun x y => Subtype.ext
      ((hA0 x x.2).trans (hA0 y y.2).symm)⟩
    have : Nonempty {x : A 0 // p • x = 0} := ⟨⟨0, smul_zero _⟩⟩
    rw [Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩] at h
    exact (Nat.pow_eq_one.1 h.symm).resolve_left hp.one_lt.ne'
  have h1 : ∀ i, t i + c i + t (i + 1) = quotientSphereBetti n s i := fun i => by
    refine Nat.pow_right_injective hp.two_le ?_
    change p ^ _ = p ^ _
    rw [← hB]
    exact ((hm i).card_eq (hm (i + 1)) (ρ i) (β i) (hρ _) (hβ i) (hA i)).symm
  have hc0 : 1 ≤ c 0 := by
    by_contra h'
    obtain ⟨x, hx⟩ := hne
    have hc0 : c 0 = 0 := by omega
    obtain ⟨e⟩ := hm 0
    refine hx (e.injective ?_)
    rw [map_zero]
    exact Prod.ext (funext fun j => (Fin.cast ht0 j).elim0) (funext fun j => (Fin.cast hc0 j).elim0)
  obtain ⟨h2, h3⟩ := eq_quotientSphere_cohomology hs hc hc0 ht0 h1 i
  rw [← h2, ← h3]
  exact hm i

end Sphere

section Groups

/-- `n + s` is odd if and only if `n − r` is even, `r = s − 1`. -/
theorem odd_iff_even_sub {s : ℕ} {r : ℤ} (hr : (s : ℤ) = r + 1) (n : ℕ) :
    Odd (n + s) ↔ Even ((n : ℤ) - r) := by
  rw [← Int.odd_natCast]
  push_cast
  rw [hr]
  exact ⟨fun ⟨k, hk⟩ => ⟨k - r, by omega⟩, fun ⟨k, hk⟩ => ⟨k + r, by omega⟩⟩

variable {p : ℕ} {A : ℕ → Type*} [∀ i, AddCommGroup (A i)] {n s : ℕ}

/-- **The integral homology groups of the orbit space, `n − r` even** (`r = s − 1`): `ℤ` for
`i = 0` and `i = n` (`ℤ ⊕ ℤ` for `i = n = 0`), `ℤ_p` for `i = r + 2, r + 4, …, n − 2`, and zero
otherwise. -/
theorem quotientSphere_homology_groups_of_even
    (h : ∀ i, IsMixedGroup p (A i) (quotientSphereTorsion n s i) (quotientSphereFree n s i))
    {r : ℤ} (hr : (s : ℤ) = r + 1) (he : Even ((n : ℤ) - r)) :
    (n ≠ 0 → Nonempty (A 0 ≃+ ℤ) ∧ Nonempty (A n ≃+ ℤ)) ∧
      (n = 0 → Nonempty (A 0 ≃+ (Fin 2 → ℤ))) ∧
      (∀ i : ℕ, r + 2 ≤ i → (i : ℤ) ≤ n - 2 → Even ((i : ℤ) - r) → Nonempty (A i ≃+ ZMod p)) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ n → ¬ (r + 2 ≤ i ∧ (i : ℤ) ≤ n - 2 ∧ Even ((i : ℤ) - r)) →
        Subsingleton (A i) := by
  have hn : Odd (n + s) := by
    obtain ⟨k, hk⟩ := he
    exact (Int.odd_natCast _).1 ⟨k + r, by push_cast; omega⟩
  have hpar : ∀ i : ℕ, Odd (i + s) ↔ Even ((i : ℤ) - r) := fun i => by
    rw [← Int.odd_natCast]
    push_cast
    rw [hr]
    exact ⟨fun ⟨k, hk⟩ => ⟨k - r, by omega⟩, fun ⟨k, hk⟩ => ⟨k + r, by omega⟩⟩
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun h0 => ?_, fun i h1 h2 h3 => ?_, fun i h0 hin h1 => ?_⟩
  · have := h 0
    rw [quotientSphereTorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right (by omega)] at this
    exact this.nonempty_int
  · have := h n
    rw [quotientSphereTorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_right h0,
      ite_eq_left ⟨rfl, hn⟩] at this
    exact this.nonempty_int
  · subst h0
    have := h 0
    rw [quotientSphereTorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_left ⟨rfl, hn⟩] at this
    exact this.nonempty_free
  · have := h i
    rw [quotientSphereTorsion, quotientSphereFree,
      ite_eq_left ⟨by omega, by omega, (hpar i).2 h3⟩, ite_eq_right (by omega),
      ite_eq_right (by omega)] at this
    exact this.nonempty_zmod
  · have := h i
    rw [quotientSphereTorsion, quotientSphereFree, ite_eq_right ?_, ite_eq_right h0,
      ite_eq_right (by omega)] at this
    · exact this.subsingleton
    · rintro ⟨h2, h3, h4⟩
      have h5 := (hpar i).1 h4
      obtain ⟨k, hk⟩ := h5
      obtain ⟨l, hl⟩ := he
      exact h1 ⟨by omega, by omega, k, hk⟩

/-- **The integral homology groups of the orbit space, `n − r` odd** (`r = s − 1`): `ℤ` for `i = 0`,
`ℤ_p` for `i = r + 2, r + 4, …, n − 1`, and zero otherwise. -/
theorem quotientSphere_homology_groups_of_odd
    (h : ∀ i, IsMixedGroup p (A i) (quotientSphereTorsion n s i) (quotientSphereFree n s i))
    {r : ℤ} (hr : (s : ℤ) = r + 1) (he : Odd ((n : ℤ) - r)) :
    Nonempty (A 0 ≃+ ℤ) ∧
      (∀ i : ℕ, r + 2 ≤ i → (i : ℤ) ≤ n - 1 → Even ((i : ℤ) - r) → Nonempty (A i ≃+ ZMod p)) ∧
      ∀ i : ℕ, i ≠ 0 → ¬ (r + 2 ≤ i ∧ (i : ℤ) ≤ n - 1 ∧ Even ((i : ℤ) - r)) →
        Subsingleton (A i) := by
  have hpar : ∀ i : ℕ, Odd (i + s) ↔ Even ((i : ℤ) - r) := fun i => by
    rw [← Int.odd_natCast]
    push_cast
    rw [hr]
    exact ⟨fun ⟨k, hk⟩ => ⟨k - r, by omega⟩, fun ⟨k, hk⟩ => ⟨k + r, by omega⟩⟩
  have hn : ¬ Odd (n + s) := fun h' => Int.not_even_iff_odd.2 he ((hpar n).1 h')
  refine ⟨?_, fun i h1 h2 h3 => ?_, fun i h0 h1 => ?_⟩
  · have := h 0
    rw [quotientSphereTorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right (fun h' => hn h'.2)] at this
    exact this.nonempty_int
  · have := h i
    rw [quotientSphereTorsion, quotientSphereFree,
      ite_eq_left ⟨by omega, by omega, (hpar i).2 h3⟩, ite_eq_right (by omega),
      ite_eq_right (fun h' => hn h'.2)] at this
    exact this.nonempty_zmod
  · have := h i
    rw [quotientSphereTorsion, quotientSphereFree, ite_eq_right ?_, ite_eq_right h0,
      ite_eq_right (fun h' => hn h'.2)] at this
    · exact this.subsingleton
    · rintro ⟨h2, h3, h4⟩
      exact h1 ⟨by omega, by omega, (hpar i).1 h4⟩

/-- **The integral cohomology groups of the orbit space, `n − r` even** (`r = s − 1`): `ℤ` for
`i = 0` and `i = n` (`ℤ ⊕ ℤ` for `i = n = 0`), `ℤ_p` for `i = r + 3, r + 5, …, n − 1`, and zero
otherwise. -/
theorem quotientSphere_cohomology_groups_of_even
    (h : ∀ i, IsMixedGroup p (A i) (quotientSphereCotorsion n s i) (quotientSphereFree n s i))
    {r : ℤ} (hr : (s : ℤ) = r + 1) (he : Even ((n : ℤ) - r)) :
    (n ≠ 0 → Nonempty (A 0 ≃+ ℤ) ∧ Nonempty (A n ≃+ ℤ)) ∧
      (n = 0 → Nonempty (A 0 ≃+ (Fin 2 → ℤ))) ∧
      (∀ i : ℕ, r + 3 ≤ i → (i : ℤ) ≤ n - 1 → Odd ((i : ℤ) - r) → Nonempty (A i ≃+ ZMod p)) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ n → ¬ (r + 3 ≤ i ∧ (i : ℤ) ≤ n - 1 ∧ Odd ((i : ℤ) - r)) →
        Subsingleton (A i) := by
  have hn : Odd (n + s) := by
    obtain ⟨k, hk⟩ := he
    exact (Int.odd_natCast _).1 ⟨k + r, by push_cast; omega⟩
  have hpar : ∀ i : ℕ, Even (i + s) ↔ Odd ((i : ℤ) - r) := fun i => by
    rw [← Int.even_natCast]
    push_cast
    rw [hr]
    exact ⟨fun ⟨k, hk⟩ => ⟨k - r - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + r + 1, by omega⟩⟩
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun h0 => ?_, fun i h1 h2 h3 => ?_, fun i h0 hin h1 => ?_⟩
  · have := h 0
    rw [quotientSphereCotorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right (by omega)] at this
    exact this.nonempty_int
  · have := h n
    rw [quotientSphereCotorsion, quotientSphereFree,
      ite_eq_right (fun h' => Nat.not_even_iff_odd.2 hn h'.2.2), ite_eq_right h0,
      ite_eq_left ⟨rfl, hn⟩] at this
    exact this.nonempty_int
  · subst h0
    have := h 0
    rw [quotientSphereCotorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_left ⟨rfl, hn⟩] at this
    exact this.nonempty_free
  · have := h i
    rw [quotientSphereCotorsion, quotientSphereFree,
      ite_eq_left ⟨by omega, by omega, (hpar i).2 h3⟩, ite_eq_right (by omega),
      ite_eq_right (by omega)] at this
    exact this.nonempty_zmod
  · have := h i
    rw [quotientSphereCotorsion, quotientSphereFree, ite_eq_right ?_, ite_eq_right h0,
      ite_eq_right (by omega)] at this
    · exact this.subsingleton
    · rintro ⟨h2, h3, h4⟩
      exact h1 ⟨by omega, by omega, (hpar i).1 h4⟩

/-- **The integral cohomology groups of the orbit space, `n − r` odd** (`r = s − 1`): `ℤ` for
`i = 0`, `ℤ_p` for `i = r + 3, r + 5, …, n`, and zero otherwise. -/
theorem quotientSphere_cohomology_groups_of_odd
    (h : ∀ i, IsMixedGroup p (A i) (quotientSphereCotorsion n s i) (quotientSphereFree n s i))
    {r : ℤ} (hr : (s : ℤ) = r + 1) (he : Odd ((n : ℤ) - r)) :
    Nonempty (A 0 ≃+ ℤ) ∧
      (∀ i : ℕ, r + 3 ≤ i → i ≤ n → Odd ((i : ℤ) - r) → Nonempty (A i ≃+ ZMod p)) ∧
      ∀ i : ℕ, i ≠ 0 → ¬ (r + 3 ≤ i ∧ i ≤ n ∧ Odd ((i : ℤ) - r)) → Subsingleton (A i) := by
  have hpar : ∀ i : ℕ, Even (i + s) ↔ Odd ((i : ℤ) - r) := fun i => by
    rw [← Int.even_natCast]
    push_cast
    rw [hr]
    exact ⟨fun ⟨k, hk⟩ => ⟨k - r - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + r + 1, by omega⟩⟩
  have hn : ¬ Odd (n + s) := Nat.not_odd_iff_even.2 ((hpar n).2 he)
  refine ⟨?_, fun i h1 h2 h3 => ?_, fun i h0 h1 => ?_⟩
  · have := h 0
    rw [quotientSphereCotorsion, quotientSphereFree, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right (fun h' => hn h'.2)] at this
    exact this.nonempty_int
  · have := h i
    rw [quotientSphereCotorsion, quotientSphereFree,
      ite_eq_left ⟨by omega, h2, (hpar i).2 h3⟩, ite_eq_right (by omega),
      ite_eq_right (fun h' => hn h'.2)] at this
    exact this.nonempty_zmod
  · have := h i
    rw [quotientSphereCotorsion, quotientSphereFree, ite_eq_right ?_, ite_eq_right h0,
      ite_eq_right (fun h' => hn h'.2)] at this
    · exact this.subsingleton
    · rintro ⟨h2, h3, h4⟩
      exact h1 ⟨by omega, h3, (hpar i).1 h4⟩

end Groups

section Parity

variable {p : ℕ} [Fact p.Prime] {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] {t c a : ℕ}

/-- **Free ranks and trivial actions, first part**: if `tr ∘ π` is the multiplication by `p` on
`Z ≅ ℤᵃ` (which holds if the action on `Z` is trivial), then `A ≅ (ℤ/p)ᵗ × ℤᶜ` has `a ≤ c`. -/
theorem le_of_transfer_comp_eq (hA : IsMixedGroup p A t c) (e : Z ≃+ (Fin a → ℤ)) (tr : A →+ Z)
    (π : Z →+ A) (h : ∀ z, tr (π z) = p • z) : a ≤ c := by
  obtain ⟨f⟩ := hA
  have hp0 := (Fact.out : p.Prime).ne_zero
  let φ : (Fin a → ℤ) →ₗ[ℤ] (Fin c → ℤ) := ((AddMonoidHom.snd _ _).comp
    (f.toAddMonoidHom.comp (π.comp e.symm.toAddMonoidHom))).toIntLinearMap
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
    have hx' : (f (π (e.symm x))).2 = 0 := hx
    have h1 : p • π (e.symm x) = 0 := f.injective (by
      rw [map_nsmul, map_zero]
      refine Prod.ext (funext fun j => ?_) ?_
      · change p • (f (π (e.symm x))).1 j = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · change p • (f (π (e.symm x))).2 = 0
        rw [hx', smul_zero])
    have h2 : p • p • e.symm x = 0 := by rw [← h, ← map_zero tr, ← h1, map_nsmul]
    have h3 : p • p • x = 0 := by
      have := congrArg e h2
      rwa [map_nsmul, map_nsmul, e.apply_symm_apply, map_zero] at this
    exact ((smul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hp0)).resolve_left hp0)
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this

/-- `n + s` is odd if and only if the group in degree `n` has the free rank of an `n`-sphere. -/
theorem odd_iff_quotientSphereFree_eq (n s : ℕ) :
    Odd (n + s) ↔ quotientSphereFree n s n = sphereBetti n n := by
  rw [quotientSphereFree, sphereBetti]
  by_cases h : Odd (n + s) <;> simp [h]

/-- **Free ranks and trivial actions, second part**: if `A ≅ (ℤ/p)ᵗ × ℤᵃ`, `Z ≅ ℤᵃ` and
`tr : A → Z` satisfies `π ∘ tr = p`, then every endomorphism `γ` of `Z` with `γ ∘ tr = tr` is the
identity: the image of `tr` has finite index. -/
theorem eq_self_of_comp_transfer_eq (hA : IsMixedGroup p A t a) (e : Z ≃+ (Fin a → ℤ))
    (tr : A →+ Z) (π : Z →+ A) (h : ∀ x, π (tr x) = p • x) (γ : Z →+ Z)
    (hγ : ∀ x, γ (tr x) = tr x) (z : Z) : γ z = z := by
  obtain ⟨f⟩ := hA
  have hp0 := (Fact.out : p.Prime).ne_zero
  let φ : (Fin a → ℤ) →ₗ[ℤ] (Fin a → ℤ) := (e.toAddMonoidHom.comp (tr.comp
    (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))).toIntLinearMap
  have hφ : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have h1 : tr (f.symm (0, x)) = 0 := e.injective (hx.trans (map_zero e).symm)
    have h2 : p • f.symm (0, x) = 0 := by rw [← h, h1, map_zero]
    have h3 := congrArg f h2
    rw [map_nsmul, f.apply_symm_apply, map_zero] at h3
    exact (smul_eq_zero.1 (congrArg Prod.snd h3)).resolve_left hp0
  have hdet : LinearMap.det φ ≠ 0 := fun h0 =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' hφ
  let δ : Z →+ (Fin a → ℤ) := e.toAddMonoidHom.comp γ - e.toAddMonoidHom
  have hδ : ∀ w, δ (e.symm (φ w)) = 0 := fun w => by
    change e (γ (e.symm (e (tr (f.symm (0, w)))))) - e (e.symm (e (tr (f.symm (0, w))))) = 0
    rw [e.symm_apply_apply, hγ, sub_self]
  -- `det φ • z` lies in the image of `φ`
  have hadj : φ (LinearMap.toMatrix' φ |>.adjugate.mulVec (e z)) = LinearMap.det φ • e z := by
    have hM : φ = Matrix.toLin' (LinearMap.toMatrix' φ) := (Matrix.toLin'_toMatrix' φ).symm
    conv_lhs => rw [hM, Matrix.toLin'_apply, LinearMap.toMatrix'_toLin', Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [LinearMap.det_toMatrix']
  have h4 := hδ ((LinearMap.toMatrix' φ).adjugate.mulVec (e z))
  rw [hadj, map_zsmul, e.symm_apply_apply, map_zsmul] at h4
  have h5 : e (γ z) - e z = 0 := (smul_eq_zero.1 h4).resolve_left hdet
  exact e.injective (sub_eq_zero.1 h5)

end Parity

end TopComb.Cech
