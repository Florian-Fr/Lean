module

public import TopComb.Cohomology.ConfigurationQuotients
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Lexicographic charts of the space of unordered configurations

Let `n = N + 1` and let `F(ℝ^d, n)/𝔖_n` be the space of sets of `n` points of `ℝ^d`. Order the
points of a set lexicographically, `x₀ < x₁ < ⋯ < x_N`, and let `l k` be the first coordinate in
which `x_k` and `x_{k+1}` differ. The sets with the same `l : Fin N → Fin d` form a cell of
codimension `codim l = ∑ l k` (coordinates are counted from `0`).

* `cell l`: the lexicographically increasing tuples of type `l`;
* `chart l`: the tuples with `x_i^m < x_j^m` for `i < j`, where `m` is the minimum of the numbers
  `l k` of the gaps `k` between `i` and `j`. This set is open and convex, and `cell l` is its
  intersection with a linear subspace of codimension `codim l` (`mem_cell_iff`, `gaps`,
  `gapsSection`);
* `proj_injOn_chart`: a set of points has at most one numbering in `chart l`;
* `exists_mem_cell`: every set of `n` points has a numbering in some `cell l`;
* `codim_le_of_proj_eq`, `eq_of_proj_eq`: if a set has numberings in `chart l` and in `cell l'`,
  then `codim l' ≤ codim l`, with equality only if `l' = l`.

For `d = 2` these cells were used by D. B. Fuks (1970), and for all `d` by V. A. Vassiliev and by
C. Giusti and D. Sinha, *Fox–Neuwirth cell structures and the cohomology of symmetric groups*
(2012).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Topology
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

variable {d N : ℕ}

/-- Tuples of `N + 1` points of `ℝ^d`. -/
abbrev Tuple (d N : ℕ) : Type := Fin (N + 1) → Vec d

/-- The codimension of the cell of type `l`. -/
def codim (l : Fin N → Fin d) : ℕ := ∑ k, (l k : ℕ)

/-- The lexicographically increasing tuples such that the points `k` and `k + 1` first differ in the
coordinate `l k`. -/
def cell (l : Fin N → Fin d) : Set (Tuple d N) :=
  {x | ∀ k, (∀ m < l k, x k.castSucc m = x k.succ m) ∧ x k.castSucc (l k) < x k.succ (l k)}

/-- The tuples such that the points `i < j` are ordered by the coordinate `m`, the minimum of the
numbers `l k` for the gaps `k` between `i` and `j`. -/
def chart (l : Fin N → Fin d) : Set (Tuple d N) :=
  {x | ∀ (i j : Fin (N + 1)) (k : Fin N), i.1 ≤ k.1 → k.1 < j.1 →
    (∀ k' : Fin N, i.1 ≤ k'.1 → k'.1 < j.1 → l k ≤ l k') → x i (l k) < x j (l k)}

variable {l l' : Fin N → Fin d} {x y : Tuple d N}

theorem isOpen_chart (l : Fin N → Fin d) : IsOpen (chart l) := by
  simp only [chart, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)

theorem convex_chart (l : Fin N → Fin d) : Convex ℝ (chart l) := by
  intro x hx y hy a b ha hb hab i j k h₁ h₂ h₃
  have hx' := hx i j k h₁ h₂ h₃
  have hy' := hy i j k h₁ h₂ h₃
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha
  · have : b = 1 := by linarith
    subst this
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hx' ha, mul_le_mul_of_nonneg_left hy'.le hb]

theorem exists_min_gap (l : Fin N → Fin d) {i j : Fin (N + 1)} (h : i < j) :
    ∃ k : Fin N, i.1 ≤ k.1 ∧ k.1 < j.1 ∧ ∀ k' : Fin N, i.1 ≤ k'.1 → k'.1 < j.1 → l k ≤ l k' := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun k : Fin N ↦ i.1 ≤ k.1 ∧ k.1 < j.1) l ⟨⟨i.1, by omega⟩, by simpa using h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmin
  exact ⟨k, hk.1, hk.2, fun k' h₁ h₂ ↦ hmin k' ⟨h₁, h₂⟩⟩

theorem cell_subset_chart (l : Fin N → Fin d) : cell l ⊆ chart l := by
  intro x hx i j k h₁ h₂ h₃
  have key (t : ℕ) (ht : t < N + 1) (hit : i.1 ≤ t) (htj : t ≤ j.1) :
      x i (l k) ≤ x ⟨t, ht⟩ (l k) ∧ (k.1 < t → x i (l k) < x ⟨t, ht⟩ (l k)) := by
    induction t, hit using Nat.le_induction with
    | base => exact ⟨le_rfl, fun h ↦ absurd h (by omega)⟩
    | succ t hit ih =>
      obtain ⟨h, h'⟩ := ih (by omega) (by omega)
      let g : Fin N := ⟨t, by omega⟩
      have hg := h₃ g hit htj
      have hstep : x ⟨t, by omega⟩ (l k) ≤ x ⟨t + 1, ht⟩ (l k) := by
        rcases eq_or_lt_of_le hg with he | hlt
        · rw [he]; exact (hx g).2.le
        · exact ((hx g).1 _ hlt).le
      refine ⟨h.trans hstep, fun hkt ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkt) with he | hlt
      · have hkg : k = g := Fin.ext he
        refine h.trans_lt ?_
        rw [hkg]
        exact (hx g).2
      · exact (h' hlt).trans_le hstep
  exact (key j.1 j.2 (h₁.trans h₂.le) le_rfl).2 h₂

theorem injective_of_mem_chart (hx : x ∈ chart l) : Function.Injective x := by
  refine .of_lt_imp_ne fun i j h hij ↦ ?_
  obtain ⟨k, h₁, h₂, h₃⟩ := exists_min_gap l h
  exact absurd (congrArg (· (l k)) hij) (hx i j k h₁ h₂ h₃).ne

/-! ### The linear equations of a cell -/

/-- The pairs of a gap `k` and a coordinate `m < l k`. -/
abbrev GapIndex (l : Fin N → Fin d) : Type := {q : Fin N × Fin d // q.2 < l q.1}

theorem card_gapIndex (l : Fin N → Fin d) : Fintype.card (GapIndex l) = codim l := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.card_filter]
  exact (congrArg Finset.card (by ext; simp)).trans (Fin.card_Iio (l k))

/-- The differences of the coordinates `m < l k` of the points `k` and `k + 1`. -/
def gaps (l : Fin N → Fin d) : Tuple d N →L[ℝ] EuclideanSpace ℝ (GapIndex l) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun q ↦ x q.1.1.succ q.1.2 - x q.1.1.castSucc q.1.2
      map_add' x y := by ext q; simp; ring
      map_smul' a x := by ext q; simp; ring }

@[simp] theorem gaps_apply (l : Fin N → Fin d) (x : Tuple d N) (q : GapIndex l) :
    gaps l x q = x q.1.1.succ q.1.2 - x q.1.1.castSucc q.1.2 := rfl

/-- A linear section of `gaps`. -/
def gapsSection (l : Fin N → Fin d) : EuclideanSpace ℝ (GapIndex l) →L[ℝ] Tuple d N :=
  LinearMap.toContinuousLinearMap
    { toFun v i := WithLp.toLp 2 fun m ↦
        ∑ k : Fin N, if h : k.1 < i.1 ∧ m < l k then v ⟨(k, m), h.2⟩ else 0
      map_add' v w := by
        ext i m
        simp only [PiLp.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      map_smul' a v := by
        ext i m
        simp only [PiLp.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp }

theorem gaps_gapsSection (l : Fin N → Fin d) (v : EuclideanSpace ℝ (GapIndex l)) :
    gaps l (gapsSection l v) = v := by
  ext ⟨⟨k, m⟩, h⟩
  change (∑ k' : Fin N, if h : k'.1 < k.1 + 1 ∧ m < l k' then v ⟨(k', m), h.2⟩ else 0) -
    (∑ k' : Fin N, if h : k'.1 < k.1 ∧ m < l k' then v ⟨(k', m), h.2⟩ else 0) = _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [dite_eq_left ⟨Nat.lt_succ_self _, h⟩, dite_eq_right (by omega), sub_zero]
  · intro k' _ hk'
    have hne : k'.1 ≠ k.1 := fun h ↦ hk' (Fin.ext h)
    by_cases h₁ : k'.1 < k.1 ∧ m < l k'
    · rw [dite_eq_left h₁, dite_eq_left ⟨h₁.1.trans (Nat.lt_succ_self _), h₁.2⟩, sub_self]
    · rw [dite_eq_right h₁, dite_eq_right fun h₂ ↦ h₁ ⟨by omega, h₂.2⟩, sub_self]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

theorem gaps_eq_zero_iff : gaps l x = 0 ↔ ∀ k, ∀ m < l k, x k.castSucc m = x k.succ m := by
  constructor
  · intro h k m hm
    have := congrArg (· ⟨(k, m), hm⟩) h
    exact (sub_eq_zero.mp this).symm
  · intro h
    ext ⟨⟨k, m⟩, hm⟩
    exact sub_eq_zero.mpr (h k m hm).symm

theorem mem_cell_iff : x ∈ cell l ↔ x ∈ chart l ∧ gaps l x = 0 := by
  rw [gaps_eq_zero_iff]
  refine ⟨fun h ↦ ⟨cell_subset_chart l h, fun k ↦ (h k).1⟩, fun h k ↦ ⟨h.2 k, ?_⟩⟩
  exact h.1 k.castSucc k.succ k le_rfl (Nat.lt_succ_self _) fun k' h₁ h₂ ↦
    (congrArg l (Fin.ext (Nat.le_antisymm h₁ (Nat.lt_succ_iff.mp h₂)))).le

theorem nonempty_cell (l : Fin N → Fin d) : (cell l).Nonempty := by
  let c (i : ℕ) (m : Fin d) : ℕ := (Finset.univ.filter fun k : Fin N ↦ k.1 < i ∧ l k ≤ m).card
  refine ⟨fun i ↦ WithLp.toLp 2 fun m ↦ (c i.1 m : ℝ), fun k ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
  · refine congrArg (Nat.cast (R := ℝ) ∘ Finset.card) (Finset.filter_congr fun k' _ ↦ ?_)
    simp only [Fin.val_castSucc, Fin.val_succ]
    refine ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne (by omega) fun he ↦ ?_, h.2⟩⟩
    obtain rfl : k' = k := Fin.ext he
    exact absurd h.2 (not_le.mpr hm)
  · refine Nat.cast_lt.mpr (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_))
    · intro k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
      exact fun h ↦ ⟨by omega, h.2⟩
    · exact ⟨k, by simp, by simp⟩

/-! ### Uniqueness of numberings in a chart -/

theorem mem_of_perm_mem {σ : Equiv.Perm (Fin (N + 1))} {s : Set (Fin (N + 1))}
    (h : Set.MapsTo σ s s) {i : Fin (N + 1)} (hi : σ i ∈ s) : i ∈ s := by
  have he : σ '' s = s := Set.eq_of_subset_of_ncard_le h.image_subset
    (Set.ncard_image_of_injective s σ.injective).ge
  rw [← he] at hi
  obtain ⟨j, hj, hji⟩ := hi
  exact σ.injective hji ▸ hj

/-- If a tuple of `chart l` and a permutation of it both lie in `chart l`, the permutation is
trivial. -/
theorem eq_one_of_mem_chart {σ : Equiv.Perm (Fin (N + 1))} (hx : x ∈ chart l)
    (hy : x ∘ σ ∈ chart l) : σ = 1 := by
  have key (v : ℕ) (k : Fin N) (hv : (l k).1 = v) (i : Fin (N + 1)) :
      i.1 ≤ k.1 ↔ (σ i).1 ≤ k.1 := by
    induction v using Nat.strong_induction_on generalizing k i with
    | _ v IH =>
    -- the block of the gap `k`: the points not separated from it by gaps of smaller level
    let b : Set (Fin (N + 1)) := {i | ∀ k' : Fin N, l k' < l k → (i.1 ≤ k'.1 ↔ k.1 < k'.1)}
    have hb (i) : σ i ∈ b ↔ i ∈ b := by
      refine forall_congr' fun k' ↦ forall_congr' fun h ↦ ?_
      rw [IH _ (hv ▸ h) k' rfl i]
    have hout (i : Fin (N + 1)) (hi : i ∉ b) (hik : i.1 ≤ k.1) : (σ i).1 ≤ k.1 := by
      simp only [b, Set.mem_ofPred_eq, not_forall] at hi
      obtain ⟨k', h, hk'⟩ := hi
      have := IH _ (hv ▸ h) k' rfl i
      omega
    have hlev (i j : Fin (N + 1)) (hi : i ∈ b) (hj : j ∈ b) (k' : Fin N) (h₁ : i.1 ≤ k'.1)
        (h₂ : k'.1 < j.1) : l k ≤ l k' := by
      by_contra h
      have := hi k' (not_le.mp h)
      have := hj k' (not_le.mp h)
      omega
    have hmaps : Set.MapsTo σ {i | i.1 ≤ k.1} {i | i.1 ≤ k.1} := by
      intro i (hik : i.1 ≤ k.1)
      by_contra hσ
      have hσ' : k.1 < (σ i).1 := not_le.mp hσ
      have hib : i ∈ b := by
        by_contra h
        exact hσ (hout i h hik)
      obtain ⟨j, hjb, hjk, hσj⟩ : ∃ j ∈ b, k.1 < j.1 ∧ (σ j).1 ≤ k.1 := by
        by_contra! h
        have hm : Set.MapsTo σ {j | j ∈ b ∧ k.1 < j.1} {j | j ∈ b ∧ k.1 < j.1} :=
          fun j hj ↦ ⟨(hb j).mpr hj.1, h j hj.1 hj.2⟩
        exact absurd (mem_of_perm_mem hm ⟨(hb i).mpr hib, hσ'⟩).2 (by omega)
      have h₁ := hy i j k hik hjk (hlev i j hib hjb)
      have h₂ := hx (σ j) (σ i) k hσj hσ' (hlev _ _ ((hb j).mpr hjb) ((hb i).mpr hib))
      exact lt_asymm h₁ h₂
    exact ⟨fun h ↦ hmaps h, fun h ↦ mem_of_perm_mem hmaps h⟩
  refine Equiv.ext fun i ↦ Fin.ext ?_
  change (σ i).1 = i.1
  exact le_antisymm (not_lt.mp fun h ↦ h.not_ge ((key _ ⟨i.1, by omega⟩ rfl i).mp le_rfl))
    (not_lt.mp fun h ↦ h.not_ge ((key _ ⟨(σ i).1, by omega⟩ rfl i).mpr le_rfl))

/-- The projection from tuples of distinct points to sets of points. -/
def proj (d N : ℕ) : C(Conf d (N + 1), UnorderedEuclidean d (N + 1)) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isOpenMap_proj (d N : ℕ) : IsOpenMap (proj d N) :=
  (Geometry.configuration_cover d (N + 1)).isCoveringMap.isOpenMap

theorem proj_surjective (d N : ℕ) : Function.Surjective (proj d N) := Quotient.mk_surjective

/-- Two tuples have the same image if and only if they differ by a permutation. -/
theorem proj_eq_iff {p q : Conf d (N + 1)} :
    proj d N p = proj d N q ↔ ∃ σ : Equiv.Perm (Fin (N + 1)), p.1 = q.1 ∘ σ := by
  have h : proj d N p = proj d N q ↔ ∃ σ : Equiv.Perm (Fin (N + 1)), σ • q = p :=
    Quotient.eq (r := MulAction.orbitRel (Equiv.Perm (Fin (N + 1))) (Conf d (N + 1)))
  rw [h]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.symm, rfl⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.symm, Subtype.ext hσ.symm⟩

/-- A set of points has at most one numbering in `chart l`. -/
theorem proj_injOn_chart {p q : Conf d (N + 1)} (hp : p.1 ∈ chart l) (hq : q.1 ∈ chart l)
    (h : proj d N p = proj d N q) : p = q := by
  obtain ⟨σ, hσ⟩ := proj_eq_iff.mp h
  have := eq_one_of_mem_chart hq (hσ ▸ hp)
  exact Subtype.ext (hσ.trans (by rw [this]; rfl))

/-! ### Every set of points lies in a cell -/

theorem strictMono_of_mem_cell (hx : x ∈ cell l) : StrictMono fun i ↦ toLex fun m ↦ x i m :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ ⟨l k, (hx k).1, (hx k).2⟩

theorem exists_mem_cell (p : Conf d (N + 1)) :
    ∃ (l : Fin N → Fin d) (q : Conf d (N + 1)), q.1 ∈ cell l ∧ proj d N q = proj d N p := by
  let f : Fin (N + 1) → Lex (Fin d → ℝ) := fun i ↦ toLex fun m ↦ p.1 i m
  have hf : Function.Injective f := fun i j h ↦ p.2 (by ext m; exact congrFun h m)
  have hσ : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  have h (k : Fin N) := Fin.strictMono_iff_lt_succ.mp hσ k
  choose l hl using h
  exact ⟨l, ⟨p.1 ∘ Tuple.sort f, p.2.comp (Tuple.sort f).injective⟩, hl,
    proj_eq_iff.mpr ⟨Tuple.sort f, rfl⟩⟩

theorem eq_of_mem_cell {p q : Conf d (N + 1)} (hp : p.1 ∈ cell l) (hq : q.1 ∈ cell l')
    (h : proj d N p = proj d N q) : l = l' := by
  obtain ⟨σ, hσ⟩ := proj_eq_iff.mp h
  have hpq : (fun i ↦ toLex fun m ↦ p.1 i m) = fun i ↦ toLex fun m ↦ q.1 i m :=
    (StrictMono.range_inj_of_wellFoundedLT (strictMono_of_mem_cell hp)
      (strictMono_of_mem_cell hq)).mp (by
      rw [hσ]
      exact σ.surjective.range_comp fun i ↦ toLex fun m ↦ q.1 i m)
  have hval (i m) : p.1 i m = q.1 i m := congrFun (congrFun hpq i) m
  funext k
  refine le_antisymm (not_lt.mp fun h ↦ (hq k).2.ne ?_) (not_lt.mp fun h ↦ (hp k).2.ne ?_)
  · rw [← hval, ← hval, (hp k).1 _ h]
  · rw [hval, hval, (hq k).1 _ h]

/-! ### Comparison of a chart and a cell -/

/-- The first coordinates, up to the coordinate `m`, of the points of a tuple. -/
def prefixes (x : Tuple d N) (m : Fin d) (i : Fin (N + 1)) : Set.Iic m → ℝ := fun m' ↦ x i m'

/-- The first point and all points after a gap `k` with `l k ≤ m`. -/
def starts (l : Fin N → Fin d) (m : Fin d) : Finset (Fin (N + 1)) :=
  insert 0 ((Finset.univ.filter fun k ↦ l k ≤ m).image Fin.succ)

theorem card_starts (l : Fin N → Fin d) (m : Fin d) :
    (starts l m).card = (Finset.univ.filter fun k ↦ l k ≤ m).card + 1 := by
  rw [starts, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.succ_injective N)]
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun k _ ↦ Fin.succ_ne_zero k

theorem le_iff_of_prefixes_eq (hx : x ∈ chart l) {m : Fin d} {i j : Fin (N + 1)}
    (h : prefixes x m i = prefixes x m j) {k : Fin N} (hk : l k ≤ m) : i.1 ≤ k.1 ↔ j.1 ≤ k.1 := by
  have key {i j : Fin (N + 1)} (h : prefixes x m i = prefixes x m j) (hi : i.1 ≤ k.1) :
      j.1 ≤ k.1 := by
    by_contra hj
    obtain ⟨g, h₁, h₂, h₃⟩ := exists_min_gap l (Fin.lt_def.mpr (hi.trans_lt (not_le.mp hj)))
    exact absurd (congrFun h ⟨l g, (h₃ k hi (not_le.mp hj)).trans hk⟩) (hx i j g h₁ h₂ h₃).ne
  exact ⟨key h, key h.symm⟩

theorem eq_of_mem_starts {m : Fin d} {i j : Fin (N + 1)} (hi : i ∈ starts l m)
    (hj : j ∈ starts l m) (h : ∀ k, l k ≤ m → (i.1 ≤ k.1 ↔ j.1 ≤ k.1)) : i = j := by
  have key {i j : Fin (N + 1)} (hj : j ∈ starts l m)
      (h : ∀ k, l k ≤ m → (i.1 ≤ k.1 ↔ j.1 ≤ k.1)) : j ≤ i := by
    by_contra hij
    simp only [starts, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    rcases hj with rfl | ⟨k, hk, rfl⟩
    · exact hij (Fin.zero_le i)
    · have := h k hk
      have : i.1 < k.1 + 1 := not_le.mp hij
      simp only [Fin.val_succ] at *
      omega
  exact le_antisymm (key hi fun k hk ↦ (h k hk).symm) (key hj h)

open Classical in
theorem card_starts_le (hx : x ∈ chart l) (m : Fin d) :
    (starts l m).card ≤ (Finset.univ.image (prefixes x m)).card := by
  rw [← Finset.card_image_of_injOn (f := prefixes x m) (s := starts l m) fun i hi j hj h ↦
    eq_of_mem_starts hi hj fun k hk ↦ le_iff_of_prefixes_eq hx h hk]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))

open Classical in
theorem card_prefixes_le (hx : x ∈ cell l) (m : Fin d) :
    (Finset.univ.image (prefixes x m)).card ≤ (starts l m).card := by
  refine (Finset.card_le_card (t := (starts l m).image (prefixes x m)) ?_).trans
    Finset.card_image_le
  intro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
  induction i using Fin.induction with
  | zero => exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  | succ k ih =>
    by_cases hk : l k ≤ m
    · exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))
    · have h : prefixes x m k.castSucc = prefixes x m k.succ :=
        funext fun m' ↦ (hx k).1 m' (lt_of_le_of_lt m'.2 (not_le.mp hk))
      exact h ▸ ih (Finset.mem_image_of_mem _ (Finset.mem_univ _))

open Classical in
theorem image_prefixes_comp (σ : Equiv.Perm (Fin (N + 1))) (m : Fin d) :
    Finset.univ.image (prefixes (x ∘ σ) m) = Finset.univ.image (prefixes x m) := by
  change Finset.univ.image (prefixes x m ∘ σ) = _
  rw [← Finset.image_image, Finset.image_univ_equiv]

theorem card_starts_le_of_proj_eq {p q : Conf d (N + 1)} (hp : p.1 ∈ chart l) (hq : q.1 ∈ cell l')
    (h : proj d N p = proj d N q) (m : Fin d) : (starts l m).card ≤ (starts l' m).card := by
  classical
  obtain ⟨σ, hσ⟩ := proj_eq_iff.mp h
  have h₁ := card_starts_le hp m
  rw [hσ, image_prefixes_comp] at h₁
  exact h₁.trans (card_prefixes_le hq m)

theorem codim_add_sum (l : Fin N → Fin d) :
    codim l + ∑ m, (starts l m).card = N * d + d := by
  have h : ∑ m, (Finset.univ.filter fun k ↦ l k ≤ m).card = ∑ k, (d - (l k : ℕ)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.card_filter]
    exact (congrArg Finset.card (by ext; simp)).trans (Fin.card_Ici (l k))
  simp only [card_starts, Finset.sum_add_distrib, h, codim]
  rw [← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦
    Nat.add_sub_cancel' (l k).2.le]
  simp

/-- If a set of points has numberings in `chart l` and in `cell l'`, the codimension of `l'` is at
most the codimension of `l`. -/
theorem codim_le_of_proj_eq {p q : Conf d (N + 1)} (hp : p.1 ∈ chart l) (hq : q.1 ∈ cell l')
    (h : proj d N p = proj d N q) : codim l' ≤ codim l := by
  have h₁ := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ card_starts_le_of_proj_eq hp hq h m
  have h₂ := codim_add_sum l
  have h₃ := codim_add_sum l'
  omega

/-- If a set of points has numberings in `chart l` and in `cell l'`, and `l`, `l'` have the same
codimension, then `l = l'`. -/
theorem eq_of_proj_eq {p q : Conf d (N + 1)} (hp : p.1 ∈ chart l) (hq : q.1 ∈ cell l')
    (h : proj d N p = proj d N q) (hc : codim l = codim l') : l = l' := by
  classical
  refine eq_of_mem_cell (mem_cell_iff.mpr ⟨hp, gaps_eq_zero_iff.mpr fun k m hm ↦ ?_⟩) hq h
  have hs : (starts l m).card = (starts l' m).card := by
    have h₂ := codim_add_sum l
    have h₃ := codim_add_sum l'
    exact (Finset.sum_eq_sum_iff_of_le fun m (_ : m ∈ Finset.univ) ↦
      card_starts_le_of_proj_eq hp hq h m).mp (by omega) m (Finset.mem_univ m)
  obtain ⟨σ, hσ⟩ := proj_eq_iff.mp h
  have himg : (starts l m).image (prefixes p.1 m) = Finset.univ.image (prefixes p.1 m) := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_image (Finset.subset_univ _)) ?_
    rw [Finset.card_image_of_injOn fun i hi j hj h ↦
      eq_of_mem_starts hi hj fun k hk ↦ le_iff_of_prefixes_eq hp h hk, hs, hσ, image_prefixes_comp]
    exact card_prefixes_le hq m
  have hmem (i) : ∃ t ∈ starts l m, prefixes p.1 m t = prefixes p.1 m i :=
    Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨s, hsm, hs'⟩ := hmem k.castSucc
  obtain ⟨t, htm, ht'⟩ := hmem k.succ
  have hst : s = t := eq_of_mem_starts hsm htm fun g hg ↦ by
    have h₁ := le_iff_of_prefixes_eq hp hs' hg
    have h₂ := le_iff_of_prefixes_eq hp ht' hg
    have h₃ : g.1 ≠ k.1 := fun he ↦ absurd hg (not_le.mpr ((Fin.ext he : g = k) ▸ hm))
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega
  exact congrFun (hs'.symm.trans (hst ▸ ht')) ⟨m, Set.self_mem_Iic⟩

end TopComb.ConfigurationCells
