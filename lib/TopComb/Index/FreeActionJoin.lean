module

public import Mathlib.Topology.Homotopy.Contractible
public import TopComb.Index.GroupGenusCompact
public import TopComb.Index.GroupGenusJoin
public import TopComb.Kneser.CompleteBox

/-!
# Equivariant maps of free spaces to joins and to spaces with a null-homotopic equivariant map

Let `G` be a finite group. The join of copies of `G` that are indexed by a finite set `V` is
`groupDeletedJoin G V`: its points are matrices `x g v ≥ 0` with sum `1` such that every column
`v` has at most one entry that is not zero. The group acts by left translation (`partShift`).

* `TopComb.GroupGenus.GenusLE.exists_map_groupDeletedJoin`: a normal `G`-space of genus at most `n`
  has an equivariant map to the join of `n` copies of `G`;
* `TopComb.exists_map_groupDeletedJoin_of_free`: every compact Hausdorff space with a free action
  of `G` has an equivariant map to the join of finitely many copies of `G`;
* `TopComb.exists_groupDeletedJoin_map_of_nullhomotopic`: if a `G`-space `Y` has an equivariant
  self-map that is null-homotopic, then the join of finitely many copies of `G` has an equivariant
  map to `Y`;
* `TopComb.exists_equivariant_map_of_free_of_nullhomotopic`: in this case every compact Hausdorff
  space with a free action of `G` has an equivariant map to `Y`.

The last two results are Lemma 5.2 of S. Avvakumov, R. Karasev, *Envy-free division using mapping
degree*, arXiv:1907.11183, for arbitrary `G`-spaces in place of spheres; the paper attributes the
lemma and its proof to A. Volovikov and refers to Lemma 3.9 of T. Bartsch, *Topological methods for
variational problems with symmetries*, Springer 1993.

The copies of `G` are added one at a time. Let `H` be a homotopy from the equivariant map `f` to
the constant map with value `y₀`, and let `F` be an equivariant map on the part of the join where
the columns in `S` do not all vanish. Let `v` be another column, `μ` the sum of the entries in the
columns `S`, and let `x g v` be the only entry of the column `v` that may be positive. The next map
is `g • H (x g v / μ, g⁻¹ • F x)` for `x g v ≤ μ` and `g • y₀` for `x g v ≥ μ`.
-/

@[expose] public section

noncomputable section

open Finset Topology

namespace TopComb

/-- A function is continuous on `D` if `D` is covered by finitely many closed sets `C i` and the
function is continuous on every `D ∩ C i`. -/
theorem continuousOn_of_finite_closed_cover {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite ι] {f : X → Y} {D : Set X} {C : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) (hD : ∀ x ∈ D, ∃ i, x ∈ C i)
    (hf : ∀ i, ContinuousOn f (D ∩ C i)) : ContinuousOn f D := by
  have h : D = ⋃ i, D ∩ C i := by
    ext x
    simpa using hD x
  intro x hx
  rw [h, ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
  intro i
  by_cases hi : x ∈ C i
  · exact hf i x ⟨hx, hi⟩
  · exact continuousWithinAt_of_notMem_closure fun h' =>
      hi ((hC i).closure_subset_iff.2 Set.inter_subset_right h')

section Join

variable {G : Type*} [Group G] [Fintype G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- A normal space with a continuous action of a finite group `G` that is covered by the translates
of `n` open slices has a continuous equivariant map to the join of `n` copies of `G`, in the
coordinates of `groupDeletedJoin`. -/
theorem GroupGenus.GenusLE.exists_map_groupDeletedJoin [NormalSpace X] {n : ℕ}
    (h : GroupGenus.GenusLE G X n) :
    ∃ p : C(X, G → Fin n → ℝ), (∀ x, p x ∈ groupDeletedJoin G (Fin n)) ∧
      ∀ (g : G) (x : X), p (g • x) = partShift g (p x) := by
  obtain ⟨f, hf⟩ := h.exists_indexedJoin_map
  let K := TauCeti.indexedJoin (fun _ : Fin n => G)
  have hc (g : G) (i : Fin n) : Continuous fun x => (f x).1 ⟨i, g⟩ :=
    ((continuous_apply (⟨i, g⟩ : Σ _ : Fin n, G)).comp
      (AbstractSimplicialComplex.continuous_realization_coe K)).comp f.continuous
  refine ⟨⟨fun x g i => (f x).1 ⟨i, g⟩, continuous_pi fun g => continuous_pi fun i => hc g i⟩,
    fun x => ?_, fun g x => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := TauCeti.mem_indexedJoin_realization_iff.1 (f x).2
    refine ⟨fun g i => h0 _, ?_, fun g k hgk => ?_⟩
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sigma, Finset.sum_comm] at h1
      exact h1
    · rw [Finset.disjoint_left]
      intro i hi hi'
      have hg : (⟨i, g⟩ : Σ _ : Fin n, G) ∈ (f x).1.support :=
        Finsupp.mem_support_iff.2 (by simpa [supp] using hi)
      have hk : (⟨i, k⟩ : Σ _ : Fin n, G) ∈ (f x).1.support :=
        Finsupp.mem_support_iff.2 (by simpa [supp] using hi')
      have h3 := TauCeti.realization_support_injOn_fst (f x) hg hk rfl
      exact hgk (congrArg (fun v : Σ _ : Fin n, G => v.2) h3)
  · ext k i
    exact hf g x i k

/-- Every compact Hausdorff space with a free continuous action of a finite group `G` has a
continuous equivariant map to the join of `n` copies of `G`, for some `n`. This is used in the
proof of Lemma 5.2 of arXiv:1907.11183. -/
theorem exists_map_groupDeletedJoin_of_free [CompactSpace X] [T2Space X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∃ (n : ℕ) (p : C(X, G → Fin n → ℝ)), (∀ x, p x ∈ groupDeletedJoin G (Fin n)) ∧
      ∀ (g : G) (x : X), p (g • x) = partShift g (p x) := by
  obtain ⟨n, hn⟩ := GroupGenus.exists_genusLE_of_free (G := G) (X := X) fun g x => hfree g x
  exact ⟨n, hn.exists_map_groupDeletedJoin⟩

end Join

section Nullhomotopic

variable {G : Type*} [Group G] [Fintype G] {V : Type*} [Fintype V] {Y : Type*} [TopologicalSpace Y]
  [MulAction G Y]

/-- The part of the join of copies of `G` where the columns in `S` do not all vanish. -/
def joinColumns (G : Type*) [Fintype G] (S : Finset V) : Set (G → V → ℝ) :=
  {x | x ∈ groupDeletedJoin G V ∧ 0 < ∑ v ∈ S, ∑ g, x g v}

omit [Fintype V] in
/-- Left translation does not change the sum of the entries of a column. -/
theorem sum_partShift_apply (k : G) (x : G → V → ℝ) (v : V) :
    ∑ g, partShift k x g v = ∑ g, x g v :=
  Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ fun _ => rfl

/-- The set `joinColumns G S` is invariant. -/
theorem partShift_mem_joinColumns {S : Finset V} (k : G) {x : G → V → ℝ}
    (hx : x ∈ joinColumns G S) : partShift k x ∈ joinColumns G S :=
  ⟨partShift_mem_groupDeletedJoin k hx.1, by simpa only [sum_partShift_apply] using hx.2⟩

/-- In every column of a point of the join all entries but one are zero. -/
theorem exists_forall_ne_eq_zero_of_mem_groupDeletedJoin {x : G → V → ℝ}
    (hx : x ∈ groupDeletedJoin G V) (v : V) : ∃ g, ∀ k, k ≠ g → x k v = 0 := by
  by_cases h : ∃ g, x g v ≠ 0
  · obtain ⟨g, hg⟩ := h
    refine ⟨g, fun k hk => ?_⟩
    by_contra h'
    exact Finset.disjoint_left.1 (hx.2.2 k g hk) (by simpa [supp] using h')
      (by simpa [supp] using hg)
  · push Not at h
    exact ⟨1, fun k _ => h k⟩

variable [ContinuousConstSMul G Y]

open Classical in
/-- The induction step: an equivariant map on the part of the join where the columns in `S` do not
all vanish gives such a map for `S ∪ {v}`. -/
theorem exists_map_joinColumns_insert {f : C(Y, Y)} (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    {y₀ : Y} (H : f.Homotopy (ContinuousMap.const Y y₀)) {S : Finset V} {v : V} (hv : v ∉ S)
    {F : (G → V → ℝ) → Y} (hF : ContinuousOn F (joinColumns G S))
    (hFe : ∀ (g : G), ∀ x ∈ joinColumns G S, F (partShift g x) = g • F x) :
    ∃ F' : (G → V → ℝ) → Y, ContinuousOn F' (joinColumns G (insert v S)) ∧
      ∀ (g : G), ∀ x ∈ joinColumns G (insert v S), F' (partShift g x) = g • F' x := by
  let μ : (G → V → ℝ) → ℝ := fun x => ∑ w ∈ S, ∑ g, x g w
  let A : G → Set (G → V → ℝ) := fun g => {x | ∀ k, k ≠ g → x k v = 0}
  let φ : G → (G → V → ℝ) → Y := fun g x =>
    if x g v ≤ μ x then g • H (Set.projIcc 0 1 zero_le_one (x g v / μ x), g⁻¹ • F x) else g • y₀
  let Φ : (G → V → ℝ) → Y := fun x => if h : ∃ g, x ∈ A g then φ h.choose x else y₀
  have hcoord (g : G) (w : V) : Continuous fun x : G → V → ℝ => x g w := continuous_apply_apply g w
  have hμc : Continuous μ := continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun g _ =>
    hcoord g w
  have hsum : ∀ g, ∀ x ∈ joinColumns G (insert v S), x ∈ A g → 0 < x g v + μ x := by
    intro g x hx hg
    have h := hx.2
    rwa [Finset.sum_insert hv, Finset.sum_eq_single g (fun k _ hk => hg k hk) (by simp)] at h
  have hmem : ∀ g, ∀ x ∈ joinColumns G (insert v S), x ∈ A g → x g v ≤ μ x →
      x ∈ joinColumns G S := fun g x hx hg hle => by
    have h := hsum g x hx hg
    exact ⟨hx.1, show 0 < μ x by linarith⟩
  have hzero : ∀ g x, x g v = 0 → 0 ≤ μ x → φ g x = f (F x) := fun g x h h' => by
    simp only [φ, h, ite_eq_left h', zero_div]
    rw [Set.projIcc_left]
    change g • H (0, _) = _
    rw [H.apply_zero, hf, smul_inv_smul]
  have hμ0 : ∀ x ∈ joinColumns G (insert v S), 0 ≤ μ x := fun x hx =>
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun g _ => hx.1.1 g w
  have hΦ : ∀ g, ∀ x ∈ joinColumns G (insert v S), x ∈ A g → Φ x = φ g x := by
    intro g x hx hg
    have h : ∃ g, x ∈ A g := ⟨g, hg⟩
    simp only [Φ, dite_eq_left h]
    by_cases hgk : h.choose = g
    · rw [hgk]
    · rw [hzero _ x (hg _ hgk) (hμ0 x hx), hzero g x (h.choose_spec _ (Ne.symm hgk)) (hμ0 x hx)]
  have hAc : ∀ g, IsClosed (A g) := fun g => by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (hcoord k v)
      continuous_const
  refine ⟨Φ, ?_, fun k x hx => ?_⟩
  · refine continuousOn_of_finite_closed_cover (ι := G × Bool)
      (C := fun i => A i.1 ∩ if i.2 then {x | x i.1 v ≤ μ x} else {x | μ x ≤ x i.1 v})
      (fun i => (hAc i.1).inter ?_) (fun x hx => ?_) fun ⟨g, b⟩ => ?_
    · split_ifs
      · exact isClosed_le (hcoord _ _) hμc
      · exact isClosed_le hμc (hcoord _ _)
    · obtain ⟨g, hg⟩ := exists_forall_ne_eq_zero_of_mem_groupDeletedJoin hx.1 v
      rcases le_total (x g v) (μ x) with h | h
      · exact ⟨(g, true), hg, by simpa using h⟩
      · exact ⟨(g, false), hg, by simpa using h⟩
    · cases b
      · refine (continuousOn_const (c := g • y₀)).congr fun x hx => ?_
        have h : μ x ≤ x g v := by simpa using hx.2.2
        rw [hΦ g x hx.1 hx.2.1]
        by_cases h' : x g v ≤ μ x
        · have h1 : x g v = μ x := le_antisymm h' h
          have h2 := hsum g x hx.1 hx.2.1
          simp only [φ, ite_eq_left h']
          rw [h1, div_self (by linarith), Set.projIcc_right]
          change g • H (1, _) = _
          rw [H.apply_one]
          rfl
        · simp only [φ, ite_eq_right h']
      · have hS : ∀ x ∈ joinColumns G (insert v S) ∩ (A g ∩ {x | x g v ≤ μ x}),
            x ∈ joinColumns G S := fun x hx => hmem g x hx.1 hx.2.1 hx.2.2
        have h : ContinuousOn (fun x => g • H (Set.projIcc 0 1 zero_le_one (x g v / μ x),
            g⁻¹ • F x)) (joinColumns G (insert v S) ∩ (A g ∩ {x | x g v ≤ μ x})) := by
          refine ((continuous_const_smul g).comp (map_continuous H)).comp_continuousOn ?_
          refine (continuous_projIcc.comp_continuousOn ?_).prodMk
            ((continuous_const_smul g⁻¹).comp_continuousOn (hF.mono hS))
          exact (hcoord g v).continuousOn.div hμc.continuousOn fun x hx => (hS x hx).2.ne'
        have h' := h.congr (g := Φ) fun x hx => by
          rw [hΦ g x hx.1 hx.2.1]
          exact ite_eq_left hx.2.2
        simpa using h'
  · obtain ⟨g, hg⟩ := exists_forall_ne_eq_zero_of_mem_groupDeletedJoin hx.1 v
    have hkx := partShift_mem_joinColumns k hx
    have hg' : partShift k x ∈ A (k * g) := fun l hl => hg _ fun h => hl (by
      rw [← h, mul_inv_cancel_left])
    have h1 : partShift k x (k * g) v = x g v := by rw [partShift_apply, inv_mul_cancel_left]
    have h2 : μ (partShift k x) = μ x := by simp only [μ, sum_partShift_apply]
    rw [hΦ g x hx hg, hΦ _ _ hkx hg']
    simp only [φ, h1, h2]
    split_ifs with h
    · rw [hFe k x (hmem g x hx hg h), mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
    · rw [mul_smul]

/-- Let `G` be a finite group and `Y` a space with a continuous action of `G`. If some equivariant
map `f : Y → Y` is null-homotopic, not necessarily through equivariant maps, then the join of
finitely many copies of `G` has a continuous equivariant map to `Y`. This is a step of the proof of
Lemma 5.2 of arXiv:1907.11183, for arbitrary `Y`. -/
theorem exists_groupDeletedJoin_map_of_nullhomotopic (V : Type*) [Fintype V] (f : C(Y, Y))
    (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) (hnull : f.Nullhomotopic) :
    ∃ u : (G → V → ℝ) → Y, ContinuousOn u (groupDeletedJoin G V) ∧
      ∀ (g : G), ∀ x ∈ groupDeletedJoin G V, u (partShift g x) = g • u x := by
  classical
  obtain ⟨y₀, ⟨H⟩⟩ := hnull
  have key : ∀ S : Finset V, ∃ F : (G → V → ℝ) → Y, ContinuousOn F (joinColumns G S) ∧
      ∀ (g : G), ∀ x ∈ joinColumns G S, F (partShift g x) = g • F x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => y₀, continuousOn_const, fun g x hx => by simpa using hx.2⟩
    | insert v S hv ih =>
      obtain ⟨F, hF, hFe⟩ := ih
      exact exists_map_joinColumns_insert hf H hv hF hFe
  have h : joinColumns G (univ : Finset V) = groupDeletedJoin G V := by
    ext x
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
    rw [Finset.sum_comm, hx.2.1]
    exact one_pos
  simpa only [h] using key univ

end Nullhomotopic

section Free

variable {G : Type*} [Group G] [Finite G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

/-- Let `Y` be a space with a continuous action of a finite group `G` and a null-homotopic
equivariant self-map. Every normal `G`-space that is covered by the translates of finitely many open
slices has a continuous equivariant map to `Y`. -/
theorem GroupGenus.GenusLE.exists_equivariant_map_of_nullhomotopic [NormalSpace X] {n : ℕ}
    (hX : GroupGenus.GenusLE G X n) (f : C(Y, Y)) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (hnull : f.Nullhomotopic) :
    ∃ F : C(X, Y), ∀ (g : G) (x : X), F (g • x) = g • F x := by
  have := Fintype.ofFinite G
  obtain ⟨p, hp, hpe⟩ := hX.exists_map_groupDeletedJoin
  obtain ⟨u, hu, hue⟩ := exists_groupDeletedJoin_map_of_nullhomotopic (Fin n) f hf hnull
  refine ⟨⟨fun x => u (p x), hu.comp_continuous p.continuous hp⟩, fun g x => ?_⟩
  change u (p (g • x)) = g • u (p x)
  rw [hpe, hue g _ (hp x)]

/-- **Maps of free spaces.** Let `Y` be a space with a continuous action of a finite group `G`. If
some equivariant map `f : Y → Y` is null-homotopic, not necessarily through equivariant maps, then
every compact Hausdorff space `X` with a free continuous action of `G` has a continuous equivariant
map to `Y`. This is Lemma 5.2 of arXiv:1907.11183, where `Y` is a sphere, for arbitrary `Y`. -/
theorem exists_equivariant_map_of_free_of_nullhomotopic [CompactSpace X] [T2Space X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (f : C(Y, Y))
    (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) (hnull : f.Nullhomotopic) :
    ∃ F : C(X, Y), ∀ (g : G) (x : X), F (g • x) = g • F x := by
  obtain ⟨n, hn⟩ := GroupGenus.exists_genusLE_of_free (G := G) (X := X) fun g x => hfree g x
  exact hn.exists_equivariant_map_of_nullhomotopic f hf hnull

end Free

end TopComb
