module

public import TopComb.Tverberg.HellCountingPairs

@[expose] public section

/-!
# Hell's lower bound on the number of Tverberg partitions

S. Hell, *On the number of Tverberg partitions in the prime power case*,
Theorem 2 (arXiv:math/0404406).

For each pair of rows choose a translate of the origin and the standard basis of
`(ℤ/p)^r`. Count the translating elements with multiplicity. A good labeling and a
basis index in each pair recover these translations. This gives the counting bound
without counting all affine bases or distinguishing the stabilizers of the translates.

The labeling assigns every vertex to a part. Thus `many_covering_tverberg_partitions`
counts partitions covering all vertices, and `many_tverberg_partitions` gives the bound
for the unordered tuples of disjoint faces in Theorem 2.
-/

noncomputable section

open Finset

namespace TopComb.HellCounting

variable {G J : Type} [DecidableEq G] {N d p q r : ℕ}

/-- Unordered disjoint nonempty faces with a common image point, covering the vertices. -/
def tverbergPartitions (q N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    Set (Finset (Finset (Fin (N + 1)))) :=
  {T ∈ ManyTverberg.tverbergSets q N f | ∀ v : Fin (N + 1), ∃ F ∈ T, v ∈ F}

/-- Every part of a good labeling contains at least one vertex. -/
theorem IsGood.nonempty {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {s : Fin (N + 1) → G}
    (hs : IsGood f s) (i : G) : (univ.filter fun v => s v = i).Nonempty := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨x, hx, -⟩ := Set.mem_iInter.mp hy i
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hx.1
  exact ⟨v, hx.2 hv⟩

theorem IsGood.injective {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {s : Fin (N + 1) → G}
    (hs : IsGood f s) : Function.Injective fun i => univ.filter fun v => s v = i := by
  intro i j hij
  obtain ⟨v, hv⟩ := hs.nonempty i
  have hv' := hv
  simp only at hij
  rw [hij] at hv'
  exact (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2

variable [Fintype G]

/-- Forget the labeling and retain the set of its fibers. -/
def parts (s : Fin (N + 1) → G) : Finset (Finset (Fin (N + 1))) :=
  univ.image fun i => univ.filter fun v => s v = i

theorem IsGood.parts_mem {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {s : Fin (N + 1) → G}
    (hs : IsGood f s) (hq : Fintype.card G = q) : parts s ∈ tverbergPartitions q N f := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [parts, card_image_of_injective _ hs.injective, card_univ, hq]
  · intro F hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
    exact hs.nonempty i
  · intro F hF H hH hFH
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hF)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hH)
    refine disjoint_left.mpr fun v hvi hvj => hFH ?_
    rw [(mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2]
  · obtain ⟨y, hy⟩ := hs
    refine ⟨y, Set.mem_iInter₂.mpr fun F hF => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
    exact Set.mem_iInter.mp hy i
  · intro v
    exact ⟨univ.filter fun w => s w = s v,
      Finset.mem_image_of_mem (fun i => univ.filter fun w => s w = i) (mem_univ (s v)),
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

open Classical in
/-- Record the unordered partition and its labeling. There are at most `q!` labelings. -/
theorem card_good_le (hq : Fintype.card G = q) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    Fintype.card {s : Fin (N + 1) → G // IsGood f s} ≤
      q.factorial * (tverbergPartitions q N f).ncard := by
  let T := tverbergPartitions q N f
  let E : {s : Fin (N + 1) → G // IsGood f s} → (Σ t : T, G ↪ t.1) :=
    fun s => ⟨⟨parts s.1, s.2.parts_mem hq⟩,
      ⟨fun i => ⟨univ.filter fun v => s.1 v = i,
        Finset.mem_image_of_mem (fun i => univ.filter fun v => s.1 v = i) (mem_univ i)⟩,
        fun _ _ h => s.2.injective (congrArg Subtype.val h)⟩⟩
  have hinj : Function.Injective E := by
    intro s t hst
    apply Subtype.ext
    funext v
    have h : (univ.filter fun w => s.1 w = s.1 v) = univ.filter fun w => t.1 w = s.1 v :=
      congrArg (fun u : Σ t : T, G ↪ t.1 => (u.2 (s.1 v)).1) hst
    have hv : v ∈ univ.filter fun w => s.1 w = s.1 v := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [h] at hv
    exact (mem_filter.mp hv).2.symm
  have hcard (t : T) : Fintype.card (G ↪ t.1) = q.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, t.2.1.1, hq, Nat.descFactorial_self]
  refine (Fintype.card_le_of_injective E hinj).trans_eq ?_
  rw [Fintype.card_sigma, sum_congr rfl fun t _ => hcard t, sum_const, card_univ, smul_eq_mul,
    mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

open Classical in
/-- Count translated labelings with one witness index per pair. -/
theorem le_card_good [CommGroup G] [Fact p.Prime] [Fintype J] [Nonempty J]
    (a : J → G) (ha : Spans a) (hexp : ∀ g : G, g ^ p = 1)
    (hq : Fintype.card G = q) (hq₂ : 2 ≤ q)
    (hN : N = (d + 1) * (q - 1)) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex N)) :
    q * q ^ ((N + 1) / 2) ≤ Fintype.card {s : Fin (N + 1) → G // IsGood f s} *
      Fintype.card J ^ ((N + 1) / 2) := by
  choose s hs hfit using fun c : Pairs N → G => exists_good_fits a c ha hexp hq hq₂ hN f hf
  choose j hj using fun c m => hfit c m
  let E : G × (Pairs N → G) → {s : Fin (N + 1) → G // IsGood f s} × (Pairs N → J) :=
    fun u => (⟨fun v => u.1 * s u.2 v, (hs u.2).mul u.1⟩, j u.2)
  have hinj : Function.Injective E := by
    rintro ⟨k, c⟩ ⟨l, c'⟩ h
    have he : (fun v => k * s c v) = fun v => l * s c' v :=
      congrArg (fun u => u.1.1) h
    have he' : j c = j c' := congrArg Prod.snd h
    have hc : c = c' := by
      funext m
      have hm := congrArg (fun t : Fin (N + 1) → G =>
        (t ⟨2 * m.val, by omega⟩)⁻¹ * t ⟨2 * m.val + 1, by omega⟩) he
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hm
      rw [hj c m, hj c' m, he'] at hm
      exact mul_right_cancel hm
    subst c'
    have hk : k = l := mul_right_cancel (congrFun he 0)
    rw [hk]
  simpa only [Fintype.card_prod, Fintype.card_fun, Pairs, Fintype.card_fin, hq] using
    Fintype.card_le_of_injective E hinj

/-- The elementary abelian label group. -/
abbrev Labels (p r : ℕ) := Multiplicative (Fin r → ZMod p)

/-- The origin (`none`) and the standard basis vectors (`some i`). -/
def basisOffsets (p r : ℕ) : Option (Fin r) → Labels p r
  | none => 1
  | some i => Multiplicative.ofAdd (fun j => if j = i then 1 else 0)

theorem spans_basisOffsets (p r : ℕ) [NeZero p] : Spans (basisOffsets p r) := by
  refine ⟨⟨none, rfl⟩, ?_⟩
  intro P h0 hstep g
  have hpow (x : Labels p r) (i : Fin r) (hx : P x) (n : ℕ) :
      P (x * basisOffsets p r (some i) ^ n) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact hstep _ _ ih
  let part (S : Finset (Fin r)) : Labels p r :=
    Multiplicative.ofAdd fun j => if j ∈ S then g.toAdd j else 0
  have hpart (S : Finset (Fin r)) : P (part S) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : part ∅ = 1 := by
        apply Multiplicative.toAdd.injective
        funext j
        simp [part]
      rwa [he]
    | @insert i S hi ih =>
      have he : part (insert i S) = part S * basisOffsets p r (some i) ^ (g.toAdd i).val := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_pow]
        funext j
        rw [Pi.add_apply, Pi.smul_apply]
        by_cases h : j = i
        · subst j
          simp [part, basisOffsets, hi, nsmul_eq_mul]
        · simp [part, basisOffsets, h]
      rw [he]
      exact hpow _ _ ih _
  have he : part univ = g := by
    apply Multiplicative.toAdd.injective
    funext j
    simp [part]
  exact he ▸ hpart univ

/-- **Hell's bound for partitions covering every vertex.** The proof of Theorem 2
of arXiv:math/0404406 counts maximal faces of the deleted join. Their corresponding
partitions use all vertices of the simplex. -/
theorem many_covering_tverberg_partitions (hp : p.Prime) (hr : 0 < r) (hq : q = p ^ r)
    (hN : N = (d + 1) * (q - 1)) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex N)) :
    1 / ((q - 1).factorial : ℝ) * ((q : ℝ) / ((r : ℝ) + 1)) ^ ((N + 1) / 2) ≤
      (tverbergPartitions q N f).ncard := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hq₂ : 2 ≤ q := by
    rw [hq]
    exact Nat.one_lt_pow hr.ne' hp.one_lt
  have hcard : Fintype.card (Labels p r) = q := by simp [Labels, ZMod.card, hq]
  have hexp (g : Labels p r) : g ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have h := (le_card_good (basisOffsets p r) (spans_basisOffsets p r) hexp hcard hq₂ hN f hf).trans
    (Nat.mul_le_mul_right _ (card_good_le hcard f))
  rw [Fintype.card_option, Fintype.card_fin, ← Nat.mul_factorial_pred (by omega : q ≠ 0),
    Nat.mul_assoc q, Nat.mul_assoc q] at h
  have h' := Nat.le_of_mul_le_mul_left h (by omega)
  have hf₀ : (0 : ℝ) < (q - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hr₀ : (0 : ℝ) < ((r : ℝ) + 1) ^ ((N + 1) / 2) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hf₀, div_pow, div_le_iff₀ hr₀,
    mul_comm ((tverbergPartitions q N f).ncard : ℝ)]
  exact_mod_cast h'

/-- **Hell's prime-power Tverberg counting theorem** (Theorem 2, arXiv:math/0404406).
Here `(N + 1) / 2` is natural-number division, i.e. the ceiling of `N / 2`. -/
theorem many_tverberg_partitions (hp : p.Prime) (hr : 0 < r) (hq : q = p ^ r)
    (hN : N = (d + 1) * (q - 1)) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex N)) :
    1 / ((q - 1).factorial : ℝ) * ((q : ℝ) / ((r : ℝ) + 1)) ^ ((N + 1) / 2) ≤
      (ManyTverberg.tverbergSets q N f).ncard := by
  refine (many_covering_tverberg_partitions hp hr hq hN f hf).trans ?_
  exact (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _))

end TopComb.HellCounting
