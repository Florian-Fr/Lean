module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Linear maps of order `p` in characteristic `p`

Let `k` be a field of characteristic `p`, and let `g` be an endomorphism of a finite-dimensional
vector space `V` with `g ^ p = 1`. The space `V` is a direct sum of Jordan blocks of `g - 1` of the
sizes `1, …, p`, by the structure theorem for modules over `k[X]`. The blocks of size `p` are free
modules over the group ring of the cyclic group with `p` elements, and the block of size `p - 1` is
the kernel of the augmentation of the group ring.

## Main results

* `ShiftSpace k m`, `exists_equiv_shiftSpace`: the Jordan block of size `m` as the space of the
  functions on `ℕ` that vanish at `i ≥ m`, with the shift, and the decomposition of `V`.
* `finrank_ker_pow_eq_sum`: the dimensions of the kernels of the powers of a sum of blocks.
* `exists_equiv_of_finrank`: if `dim (ker (g - 1))` is by one greater than
  `dim (im (1 + g + ⋯ + g ^ (p - 1)))`, so that one block has a size less than `p`, and if
  `dim V = c p + (p - 1)`, then `V` is the sum of `c` blocks of size `p` and one block of
  size `p - 1`.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace TopComb.PartitionRep

variable (k : Type*) [Field k]

/-! ### Jordan blocks -/

/-- The Jordan block of size `m`: the functions on `ℕ` that vanish at the numbers `i ≥ m`. -/
def ShiftSpace (m : ℕ) : Submodule k (ℕ → k) where
  carrier := {f | ∀ i, m ≤ i → f i = 0}
  add_mem' hf hg i hi := by rw [Pi.add_apply, hf i hi, hg i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf i hi := by rw [Pi.smul_apply, hf i hi, smul_zero]

/-- The coordinates on a Jordan block. -/
def shiftSpaceEquiv (m : ℕ) : ShiftSpace k m ≃ₗ[k] (Fin m → k) where
  toFun f i := f.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i => if h : i < m then f ⟨i, h⟩ else 0, fun _ hi => dite_eq_right hi.not_gt⟩
  left_inv f := Subtype.ext (funext fun i => by
    by_cases h : i < m
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (f.2 i (not_lt.1 h)).symm)
  right_inv f := funext fun i => dite_eq_left i.2

instance (m : ℕ) : FiniteDimensional k (ShiftSpace k m) :=
  (shiftSpaceEquiv k m).symm.finiteDimensional

theorem finrank_shiftSpace (m : ℕ) : finrank k (ShiftSpace k m) = m := by
  rw [(shiftSpaceEquiv k m).finrank_eq, finrank_fin_fun]

/-- The shift `(S f) i = f (i + 1)`. -/
def shiftMap (m : ℕ) : Module.End k (ShiftSpace k m) where
  toFun f := ⟨fun i => f.1 (i + 1), fun i hi => f.2 _ (hi.trans i.le_succ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k}

theorem shiftMap_pow_apply {m : ℕ} (j : ℕ) (f : ShiftSpace k m) (i : ℕ) :
    ((shiftMap k m ^ j) f).1 i = f.1 (i + j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine (ih (i + 1)).trans ?_
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- The kernel of a power of the shift is a Jordan block. -/
def kerShiftEquiv (m j : ℕ) :
    LinearMap.ker (shiftMap k m ^ j) ≃ₗ[k] ShiftSpace k (min j m) where
  toFun f := ⟨f.1.1, fun i hi => by
    rcases min_le_iff.1 hi with h | h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [← shiftMap_pow_apply, LinearMap.mem_ker.1 f.2]
      rfl
    · exact f.1.2 i h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨⟨f.1, fun i hi => f.2 i (min_le_of_right_le hi)⟩, by
    refine LinearMap.mem_ker.2 (Subtype.ext (funext fun i => ?_))
    rw [shiftMap_pow_apply]
    exact f.2 _ (min_le_of_left_le (Nat.le_add_left j i))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Cyclic modules**: a space `W` of dimension `m` with an endomorphism `S` and a vector `w` with
`S ^ m w = 0` that generates `W` is `k[X] / (X ^ m)`. -/
theorem exists_quotient_equiv {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (S : Module.End k W) (w : W) {m : ℕ} (hm : (S ^ m) w = 0) (hd : finrank k W = m)
    (hs : ∀ U : Submodule k W, w ∈ U → (∀ u ∈ U, S u ∈ U) → U = ⊤) :
    ∃ e : (k[X] ⧸ k[X] ∙ (X ^ m : k[X])) ≃ₗ[k] W, ∀ x, e ((X : k[X]) • x) = S (e x) := by
  let φ : k[X] →ₗ[k[X]] AEval' S := LinearMap.toSpanSingleton k[X] _ (AEval'.of S w)
  have hX (j : ℕ) (u : W) : (X ^ j : k[X]) • AEval'.of S u = AEval'.of S ((S ^ j) u) :=
    AEval'.X_pow_smul_of S u j
  have hφ : k[X] ∙ (X ^ m : k[X]) ≤ LinearMap.ker φ := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hX,
      hm, map_zero]
  let ψ : (k[X] ⧸ k[X] ∙ (X ^ m : k[X])) →ₗ[k[X]] AEval' S := (k[X] ∙ (X ^ m : k[X])).liftQ φ hφ
  let ψ' : (k[X] ⧸ k[X] ∙ (X ^ m : k[X])) →ₗ[k] W :=
    (AEval'.of S).symm.toLinearMap ∘ₗ ψ.restrictScalars k
  have hψ (x) : ψ' ((X : k[X]) • x) = S (ψ' x) := by
    change (AEval'.of S).symm (ψ _) = _
    rw [map_smul, AEval'.of_symm_X_smul]
    rfl
  have hsurj : Function.Surjective ψ' := by
    rw [← LinearMap.range_eq_top]
    refine hs _ ⟨Submodule.Quotient.mk 1, ?_⟩ ?_
    · change (AEval'.of S).symm ((1 : k[X]) • AEval'.of S w) = w
      rw [one_smul, LinearEquiv.symm_apply_apply]
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, hψ x⟩
  have hfin : finrank k (k[X] ⧸ k[X] ∙ (X ^ m : k[X])) = m :=
    (finrank_quotient_span_eq_natDegree (f := (X ^ m : k[X]))).trans (natDegree_X_pow m)
  have : FiniteDimensional k (k[X] ⧸ k[X] ∙ (X ^ m : k[X])) :=
    PowerBasis.finite (AdjoinRoot.powerBasis (pow_ne_zero m (X_ne_zero (R := k))))
  have hbij : Function.Bijective ψ' :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin.trans hd.symm)).2 hsurj, hsurj⟩
  exact ⟨LinearEquiv.ofBijective ψ' hbij, hψ⟩

theorem exists_quotient_equiv_shiftSpace (m : ℕ) :
    ∃ e : (k[X] ⧸ k[X] ∙ (X ^ m : k[X])) ≃ₗ[k] ShiftSpace k m,
      ∀ x, e ((X : k[X]) • x) = shiftMap k m (e x) := by
  let δ (j : ℕ) (hj : j < m) : ShiftSpace k m :=
    ⟨Pi.single j 1, fun i hi => Pi.single_eq_of_ne (hj.trans_le hi).ne' _⟩
  let w : ShiftSpace k m := if h : 0 < m then δ (m - 1) (Nat.sub_lt h one_pos) else 0
  refine exists_quotient_equiv (shiftMap k m) w ?_ (finrank_shiftSpace k m) fun U hw hU => ?_
  · refine Subtype.ext (funext fun i => ?_)
    rw [shiftMap_pow_apply]
    exact w.2 _ (Nat.le_add_left m i)
  · have hδ (j) : ∀ hj : m - 1 - j < m, δ (m - 1 - j) hj ∈ U := by
      induction j with
      | zero =>
        intro hj
        have h : w = δ (m - 1) hj := dite_eq_left (pos_of_gt hj)
        exact h ▸ hw
      | succ j ih =>
        intro hj
        by_cases h0 : m - 1 - j = 0
        · have h : δ (m - 1 - (j + 1)) hj = δ (m - 1 - j) (by omega) := by
            congr 1
            omega
          exact h ▸ ih (by omega)
        · have h : δ (m - 1 - (j + 1)) hj = shiftMap k m (δ (m - 1 - j) (by omega)) := by
            refine Subtype.ext (funext fun i => ?_)
            change (Pi.single (m - 1 - (j + 1)) 1 : ℕ → k) i =
              (Pi.single (m - 1 - j) 1 : ℕ → k) (i + 1)
            rw [Pi.single_apply, Pi.single_apply]
            exact if_congr (by omega) rfl rfl
          exact h ▸ hU _ (ih (by omega))
    refine eq_top_iff.2 fun f _ => ?_
    have hf : f = ∑ j : Fin m, f.1 j • δ j j.2 := by
      refine Subtype.ext (funext fun i => ?_)
      rw [Submodule.coe_sum, Finset.sum_apply]
      by_cases hi : i < m
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · change _ = f.1 i * (Pi.single i 1 : ℕ → k) i
          rw [Pi.single_eq_same, mul_one]
        · intro j _ hj
          change f.1 j * (Pi.single (j : ℕ) 1 : ℕ → k) i = 0
          rw [Pi.single_eq_of_ne (fun h => hj (Fin.ext h.symm)), mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [f.2 i (not_lt.1 hi)]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        change f.1 j * (Pi.single (j : ℕ) 1 : ℕ → k) i = 0
        rw [Pi.single_eq_of_ne (by have := j.2; omega), mul_zero]
    rw [hf]
    refine U.sum_mem fun j _ => U.smul_mem _ ?_
    have h := hδ (m - 1 - j) (by omega)
    have hj : m - 1 - (m - 1 - j) = (j : ℕ) := by omega
    simpa only [hj] using h

/-- Two cyclic modules of the same dimension are isomorphic. -/
theorem exists_equiv_shiftSpace_of_cyclic {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (S : Module.End k W) (w : W) {m : ℕ} (hm : (S ^ m) w = 0)
    (hd : finrank k W = m)
    (hs : ∀ U : Submodule k W, w ∈ U → (∀ u ∈ U, S u ∈ U) → U = ⊤) :
    ∃ e : ShiftSpace k m ≃ₗ[k] W, ∀ x, e (shiftMap k m x) = S (e x) := by
  obtain ⟨e, he⟩ := exists_quotient_equiv S w hm hd hs
  obtain ⟨e', he'⟩ := exists_quotient_equiv_shiftSpace (k := k) m
  refine ⟨e'.symm.trans e, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e'.surjective x
  rw [← he', LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, he]

/-- **The Jordan normal form of a nilpotent endomorphism.** -/
theorem exists_equiv_shiftSpace {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {T : Module.End k V} {p : ℕ} (hT : T ^ p = 0) :
    ∃ (d : ℕ) (κ : Fin d → ℕ) (E : V ≃ₗ[k] ∀ i, ShiftSpace k (κ i)),
      ∀ x i, E (T x) i = shiftMap k (κ i) (E x i) := by
  have hM : Module.IsTorsion' (AEval' T) (Submonoid.powers (X : k[X])) := fun {x} => by
    refine ⟨⟨X ^ p, p, rfl⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (AEval'.of T).surjective x
    exact (AEval'.X_pow_smul_of T v p).trans (by rw [hT, zero_smul, map_zero])
  obtain ⟨d, κ, ⟨e⟩⟩ := torsion_by_prime_power_decomposition (R := k[X]) irreducible_X hM
  choose e' he' using fun i => exists_quotient_equiv_shiftSpace (k := k) (κ i)
  let E := (((AEval'.of T).trans (e.restrictScalars k)).trans
    (DirectSum.linearEquivFunOnFintype k (Fin d)
      (fun i => k[X] ⧸ k[X] ∙ (X ^ κ i : k[X])))).trans (LinearEquiv.piCongrRight e')
  refine ⟨d, κ, E, fun x i => ?_⟩
  change e' i (e (AEval'.of T (T x)) i) = shiftMap k (κ i) (e' i (e (AEval'.of T x) i))
  rw [← he', ← AEval'.X_smul_of, map_smul]
  rfl

theorem finrank_ker_pow_eq_sum {V : Type*} [AddCommGroup V] [Module k V] {T : Module.End k V}
    {d : ℕ} {κ : Fin d → ℕ} (E : V ≃ₗ[k] ∀ i, ShiftSpace k (κ i))
    (hE : ∀ x i, E (T x) i = shiftMap k (κ i) (E x i)) (j : ℕ) :
    finrank k (LinearMap.ker (T ^ j)) = ∑ i, min j (κ i) := by
  have hE' (x i) : E ((T ^ j) x) i = (shiftMap k (κ i) ^ j) (E x i) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hE]
  have e : LinearMap.ker (T ^ j) ≃ₗ[k] ∀ i, LinearMap.ker (shiftMap k (κ i) ^ j) :=
    { toFun := fun x i => ⟨E x.1 i, by
        rw [LinearMap.mem_ker, ← hE', LinearMap.mem_ker.1 x.2, map_zero]
        rfl⟩
      map_add' := fun x y => funext fun i => Subtype.ext (by simp)
      map_smul' := fun c x => funext fun i => Subtype.ext (by simp)
      invFun := fun y => ⟨E.symm fun i => (y i).1, by
        refine LinearMap.mem_ker.2 (E.injective (funext fun i => ?_))
        rw [hE', LinearEquiv.apply_symm_apply, LinearMap.mem_ker.1 (y i).2, map_zero]
        rfl⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.1)
      right_inv := fun y => funext fun i => Subtype.ext (by simp) }
  rw [(e.trans (LinearEquiv.piCongrRight fun i => kerShiftEquiv (κ i) j)).finrank_eq,
    finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => finrank_shiftSpace k _

/-! ### Endomorphisms of order `p` -/

variable {p : ℕ} [Fact p.Prime] [CharP k p] {V : Type*} [AddCommGroup V] [Module k V]

theorem sub_one_pow_eq_geom_sum {A : Type*} [Ring A] [Algebra k A] (g : A) :
    (g - 1) ^ (p - 1) = ∑ i ∈ Finset.range p, g ^ i := by
  have hp : p.Prime := Fact.out
  have h : ((X : k[X]) - 1) ^ (p - 1) = ∑ i ∈ Finset.range p, X ^ i := by
    have h0 : (X : k[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : k)
    refine mul_right_cancel₀ h0 ?_
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, geom_sum_mul, sub_pow_char, one_pow]
  simpa using congrArg (aeval g) h

theorem sub_one_pow_eq_zero {A : Type*} [Ring A] [Algebra k A] {g : A} (hg : g ^ p = 1) :
    (g - 1) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  rw [← Nat.sub_add_cancel hp.one_le, pow_succ, sub_one_pow_eq_geom_sum (k := k), geom_sum_mul, hg,
    sub_self]

/-- **One block of size `p - 1` and otherwise blocks of size `p`**: a space with an endomorphism `g`
with `g ^ p = 1` such that the fixed vectors modulo the image of `1 + g + ⋯ + g ^ (p - 1)` have the
dimension `1` and such that the dimension of the space is `c p + (p - 1)`. -/
theorem exists_equiv_of_finrank [FiniteDimensional k V] {g : Module.End k V} (hg : g ^ p = 1)
    (h : finrank k (LinearMap.ker (g - 1)) =
      finrank k (LinearMap.range (∑ i ∈ Finset.range p, g ^ i)) + 1)
    {c : ℕ} (hc : finrank k V = c * p + (p - 1)) :
    ∃ E : V ≃ₗ[k] (Fin c → ShiftSpace k p) × ShiftSpace k (p - 1), ∀ x,
      E ((g - 1) x) = (fun i => shiftMap k p ((E x).1 i), shiftMap k (p - 1) (E x).2) := by
  have hp : p.Prime := Fact.out
  have hT : (g - 1) ^ p = 0 := sub_one_pow_eq_zero (k := k) hg
  obtain ⟨d, κ, E, hE⟩ := exists_equiv_shiftSpace hT
  have hκ := finrank_ker_pow_eq_sum E hE
  have hV : finrank k V = ∑ i, κ i := by
    rw [E.finrank_eq, finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => finrank_shiftSpace k _
  have hle (i) : κ i ≤ p := by
    have h₁ : ∑ i, min p (κ i) = ∑ i, κ i := by
      rw [← hκ, hT, LinearMap.ker_zero, finrank_top, hV]
    have h₂ := (Finset.sum_eq_sum_iff_of_le fun i _ => min_le_right p (κ i)).1 h₁ i
      (Finset.mem_univ i)
    exact h₂ ▸ min_le_left _ _
  have hone : ∑ i, (if 1 ≤ κ i ∧ κ i < p then 1 else 0) = 1 := by
    have h₁ := hκ 1
    have h₂ := hκ (p - 1)
    have h₃ := LinearMap.finrank_range_add_finrank_ker ((g - 1) ^ (p - 1))
    rw [pow_one] at h₁
    rw [sub_one_pow_eq_geom_sum (k := k), ← sub_one_pow_eq_geom_sum (k := k), h₂] at h₃
    rw [← sub_one_pow_eq_geom_sum (k := k), h₁] at h
    have h₄ : ∑ i, min 1 (κ i) + ∑ i, min (p - 1) (κ i) =
        ∑ i, κ i + ∑ i, (if 1 ≤ κ i ∧ κ i < p then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hle i
      have := hp.two_le
      split_ifs <;> omega
    omega
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one] at hone
  obtain ⟨i₀, hi₀⟩ := hone
  have hmem (i) : (1 ≤ κ i ∧ κ i < p) ↔ i = i₀ := by
    simpa using Finset.ext_iff.1 hi₀ i
  have h₀ := (hmem i₀).2 rfl
  let A : Finset (Fin d) := Finset.univ.filter fun i => κ i = p
  have hsum : ∑ i, κ i = A.card * p + κ i₀ := by
    have h₁ (i) : κ i = (if κ i = p then p else 0) + if i = i₀ then κ i₀ else 0 := by
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_right h₀.2.ne, ite_eq_left rfl, zero_add]
      · have := mt (hmem i).1 hi
        have := hle i
        rw [ite_eq_right hi]
        split_ifs <;> omega
    rw [Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hdiv : A.card = c ∧ κ i₀ = p - 1 := by
    have h₁ : κ i₀ + p * A.card = (p - 1) + p * c := by
      have := hsum.symm.trans (hV.symm.trans hc)
      linarith
    have h₂ := congrArg (· / p) h₁
    have h₃ := congrArg (· % p) h₁
    simp only [Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt h₀.2, Nat.div_eq_of_lt (Nat.sub_lt hp.pos one_pos), Nat.mod_eq_of_lt h₀.2,
      Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos), zero_add] at h₂ h₃
    exact ⟨h₂, h₃⟩
  let a : Fin c ≃ A := (Finset.equivFinOfCardEq hdiv.1).symm
  have cast {m m' : ℕ} (e : m = m') : ∃ F : ShiftSpace k m ≃ₗ[k] ShiftSpace k m',
      ∀ x, F (shiftMap k m x) = shiftMap k m' (F x) := by
    subst e
    exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩
  choose F hF using fun j : Fin c => cast (Finset.mem_filter.1 (a j).2).2
  obtain ⟨F₀, hF₀⟩ := cast hdiv.2
  let Ψ : (∀ i, ShiftSpace k (κ i)) →ₗ[k] (Fin c → ShiftSpace k p) × ShiftSpace k (p - 1) :=
    (LinearMap.pi fun j => (F j).toLinearMap ∘ₗ LinearMap.proj (a j).1).prod
      (F₀.toLinearMap ∘ₗ LinearMap.proj i₀)
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun x hx => funext fun i => ?_
    have hx₁ (j) : x (a j).1 = 0 := (F j).injective
      ((congrFun (congrArg Prod.fst hx) j).trans (map_zero _).symm)
    have hx₂ : x i₀ = 0 := F₀.injective ((congrArg Prod.snd hx).trans (map_zero _).symm)
    by_cases hi : i = i₀
    · exact hi ▸ hx₂
    by_cases hi' : κ i = p
    · have := hx₁ (a.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩⟩)
      rwa [Equiv.apply_symm_apply] at this
    · have h₁ := mt (hmem i).1 hi
      have h₂ := hle i
      exact Subtype.ext (funext fun j => (x i).2 j (by omega))
  have hfin : finrank k (∀ i, ShiftSpace k (κ i)) =
      finrank k ((Fin c → ShiftSpace k p) × ShiftSpace k (p - 1)) := by
    rw [← E.finrank_eq, hc, finrank_prod, finrank_pi_fintype, finrank_shiftSpace,
      finrank_shiftSpace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨E.trans (LinearEquiv.ofBijective Ψ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩), fun x => ?_⟩
  refine Prod.ext (funext fun j => ?_) ?_
  · exact (congrArg (F j) (hE x _)).trans (hF j _)
  · exact (congrArg F₀ (hE x _)).trans (hF₀ _)

end TopComb.PartitionRep
