module

public import TopComb.ConvexEquipartitions.FairSignedDistance
public import TopComb.ConvexEquipartitions.FairZeroProperty
public import TopComb.ConvexEquipartitions.ModelMapPoints
public import TopComb.PowerDiagrams.EqualMeasurePartition
public import TopComb.TopObstruction.NecessityGeneric

@[expose] public section

/-!
# Separating sets and the step for one number of parts

A closed subset `Y` of `X × (-1, 1)` is **separating** (`IsSeparating`) if it meets every path in
`X × ℝ` from the height `-1` to the height `1`. For a space `X` of convex bodies such a set plays
the role of a multivalued function on `X`; the graph of a continuous function `X → (-1, 1)` is
separating (`isSeparating_graph`).

Let `P C x i` be the `i`-th part of `C : X` for the configuration `x` of `n` points of `ℝ^d`,
continuous in `(C, x)` and equivariant, and let `g : X → ℝ^(d-2)` be continuous. If `Y` is
separating, then so is the set `equalPartsSet P g Y` of the pairs `(C, y)` such that, for some
configuration `x` from a fixed compact family, all pairs `(P C x i, y)` belong to `Y` and all
vectors `g (P C x i)` agree (`IsSeparating.equalPartsSet`). This is the step from the parts to the
whole in the proofs of Theorems 1.1 and 7.1 of the paper; the proof here restricts to a path before
the topological argument, the zero property of the configuration space.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057), Lemmas 4.2 and 7.2.
-/

open Set Metric

namespace TopComb.ConvexEquipartitions

/-! ### Separating sets -/

/-- **Separating sets**: closed sets of pairs `(C, y)` with `-1 < y < 1` that meet every path from
the height `-1` to the height `1`. -/
structure IsSeparating {X : Type*} [TopologicalSpace X] (Y : Set (X × ℝ)) : Prop where
  isClosed : IsClosed Y
  lt_and_lt : ∀ z ∈ Y, -1 < z.2 ∧ z.2 < 1
  exists_mem : ∀ (c : ℝ → X) (y : ℝ → ℝ), Continuous c → Continuous y → y 0 = -1 → y 1 = 1 →
    ∃ s ∈ Icc (0 : ℝ) 1, (c s, y s) ∈ Y

/-- The graph of a continuous function with values in `(-1, 1)` is separating. -/
theorem isSeparating_graph {X : Type*} [TopologicalSpace X] {h : X → ℝ} (hc : Continuous h)
    (hh : ∀ C, -1 < h C ∧ h C < 1) : IsSeparating {z : X × ℝ | h z.1 = z.2} where
  isClosed := isClosed_eq (hc.comp continuous_fst) continuous_snd
  lt_and_lt z hz := by
    rw [← show h z.1 = z.2 from hz]
    exact hh _
  exists_mem c y hcc hy h0 h1 := by
    obtain ⟨s, hs, h2⟩ := intermediate_value_Icc zero_le_one
      ((hy.sub (hc.comp hcc)).continuousOn (s := Icc 0 1)) (show (0 : ℝ) ∈ _ by
        have h3 := hh (c 0)
        have h4 := hh (c 1)
        simp only [Function.comp_apply, Pi.sub_apply, h0, h1, mem_Icc]
        constructor <;> linarith)
    exact ⟨s, hs, (sub_eq_zero.1 h2).symm⟩

/-- In a separating set there is a point over every element of `X`. -/
theorem IsSeparating.exists_mem_fiber {X : Type*} [TopologicalSpace X] {Y : Set (X × ℝ)}
    (hY : IsSeparating Y) (C : X) : ∃ y, (C, y) ∈ Y := by
  obtain ⟨s, -, hs⟩ := hY.exists_mem (fun _ => C) (fun s => 2 * s - 1) continuous_const
    (by fun_prop) (by norm_num) (by norm_num)
  exact ⟨_, hs⟩

/-! ### The compact family of configurations -/

/-- The configurations of `n` different points of `ℝ^d`. -/
abbrev Sites (d n : ℕ) : Type := {x : Fin n → Fin d → ℝ // Function.Injective x}

variable {d n : ℕ}

instance : LocallyPathConnectedSpace (Sites d n) :=
  IsOpen.locallyPathConnectedSpace (U := {x : Fin n → Fin d → ℝ | Function.Injective x}) (by
    have h : {x : Fin n → Fin d → ℝ | Function.Injective x} =
        ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, Function.Injective]
      exact forall₂_congr fun i j => not_imp_not.symm
    rw [h]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j))

/-- The compact family of configurations: the image of the complex of cells under `cellPoint`. -/
def cellSites (d n : ℕ) : Set (Sites d n) :=
  {x | x.1 ∈ cellPoint '' Realization (cellComplex d n)}

theorem isCompact_cellSites : IsCompact (cellSites d n) := by
  have h : Subtype.val '' cellSites d n = cellPoint '' Realization (cellComplex d n) := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨cellPoint q, injective_cellPoint hq⟩, ⟨q, hq, rfl⟩, rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, h]
  exact (TopObstruction.isCompact_realization freeCx_cellComplex.nonempty
    freeCx_cellComplex.down).image continuous_cellPoint

/-- The isometry of the space of configurations times the line given by a permutation. -/
def permuteSitesIsometry (σ : Equiv.Perm (Fin n)) : Sites d n × ℝ ≃ᵢ Sites d n × ℝ :=
  IsometryEquiv.mk' (fun z => (permuteSites σ z.1, z.2)) (fun z => (permuteSites σ⁻¹ z.1, z.2))
    (fun z => Prod.ext (Subtype.ext (by funext i; simp)) rfl)
    (Isometry.prodMap (f := permuteSites σ) (g := id) (Isometry.of_dist_eq fun x y => by
      simp only [Subtype.dist_eq]
      refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
        ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
      · exact dist_le_pi_dist x.1 y.1 (σ⁻¹ i)
      · simpa using dist_le_pi_dist (permuteSites σ x).1 (permuteSites σ y).1 (σ i)) isometry_id)

/-! ### The step -/

section Step

variable {X : Type*} [TopologicalSpace X] (P : X → Sites d n → Fin n → X)
  (g : X → Fin (d - 2) → ℝ) (Y : Set (X × ℝ))

/-- The pairs `(C, y)` such that for some configuration `x` of the compact family all parts of `C`
form pairs in `Y` with `y` and have the same value of `g`. -/
def equalPartsSet : Set (X × ℝ) :=
  {z | ∃ x ∈ cellSites d n, (∀ i, (P z.1 x i, z.2) ∈ Y) ∧ ∀ i j, g (P z.1 x i) = g (P z.1 x j)}

variable {P g Y}

theorem isClosed_equalPartsSet (hP : ∀ i, Continuous fun p : X × Sites d n => P p.1 p.2 i)
    (hg : Continuous g) (hY : IsClosed Y) : IsClosed (equalPartsSet P g Y) := by
  have : CompactSpace (cellSites d n) := isCompact_iff_compactSpace.1 isCompact_cellSites
  have hP' : ∀ i, Continuous fun p : cellSites d n × (X × ℝ) => P p.2.1 p.1.1 i := fun i =>
    (hP i).comp (by fun_prop : Continuous fun p : cellSites d n × (X × ℝ) => (p.2.1, p.1.1))
  have h : equalPartsSet P g Y = Prod.snd '' {p : cellSites d n × (X × ℝ) |
      (∀ i, (P p.2.1 p.1.1 i, p.2.2) ∈ Y) ∧ ∀ i j, g (P p.2.1 p.1.1 i) = g (P p.2.1 p.1.1 j)} := by
    ext z
    exact ⟨fun ⟨x, hx, h⟩ => ⟨(⟨x, hx⟩, z), h, rfl⟩, fun ⟨p, h, hp⟩ => hp ▸ ⟨p.1.1, p.1.2, h⟩⟩
  rw [h]
  refine isClosedMap_snd_of_compactSpace _ ?_
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun i => ?_).inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  · exact hY.preimage ((hP' i).prodMk (by fun_prop))
  · exact isClosed_eq (hg.comp (hP' i)) (hg.comp (hP' j))

/-- **The step for `n` parts** (cf. Lemmas 4.2 and 7.2 of A. Akopyan, S. Avvakumov and R. Karasev,
*Convex fair partitions into an arbitrary number of pieces*, arXiv:1804.03057). Let the parts
`P C x i`, for `i` in `Fin n`, depend continuously and equivariantly on `C` and on the configuration
`x`, and let `n` have the zero property. If `Y` is separating, then so is the set of the pairs
`(C, y)` for which all parts of `C`, for some configuration from the compact family, form pairs in
`Y` with the same `y`, and have the same vector `g`. -/
theorem IsSeparating.equalPartsSet (hn : 0 < n) (hZ : ZeroProperty d n)
    (hP : ∀ i, Continuous fun p : X × Sites d n => P p.1 p.2 i)
    (hPe : ∀ C (σ : Equiv.Perm (Fin n)) x i, P C (permuteSites σ x) i = P C x (σ⁻¹ i))
    (hg : Continuous g) (hY : IsSeparating Y) : IsSeparating (equalPartsSet P g Y) where
  isClosed := isClosed_equalPartsSet hP hg hY.isClosed
  lt_and_lt := fun z ⟨x, _, h, _⟩ => hY.lt_and_lt (P z.1 x ⟨0, hn⟩, z.2) (h ⟨0, hn⟩)
  exists_mem c y hc hy h0 h1 := by
    classical
    -- the pairs of a configuration and a time for which the part with the index `i` is in `Y`
    let A : Fin n → Set (Sites d n × ℝ) := fun i => {z | (P (c z.2) z.1 i, y z.2) ∈ Y}
    let S : Set (Sites d n × ℝ) := {z | z.2 = 0}
    have hPc : ∀ i, Continuous fun z : Sites d n × ℝ => P (c z.2) z.1 i := fun i =>
      (hP i).comp (by fun_prop : Continuous fun z : Sites d n × ℝ => (c z.2, z.1))
    have hA : ∀ i, IsClosed (A i) := fun i =>
      hY.isClosed.preimage ((hPc i).prodMk (hy.comp continuous_snd))
    have hne : ∀ i, Sites d n → (A i).Nonempty := fun i x => by
      obtain ⟨s, -, hs⟩ := hY.exists_mem (fun s => P (c s) x i) y
        ((hPc i).comp (by fun_prop : Continuous fun s : ℝ => (x, s))) hy h0 h1
      exact ⟨(x, s), hs⟩
    have hsep : ∀ i, ∀ z ∈ S, ∀ w ∈ {w : Sites d n × ℝ | w.2 = 1}, ¬JoinedIn (A i)ᶜ z w := by
      rintro i z hz w hw ⟨γ, hγ⟩
      obtain ⟨s, hs, h⟩ := hY.exists_mem (fun s => P (c (γ.extend s).2) (γ.extend s).1 i)
        (fun s => y (γ.extend s).2) ((hPc i).comp γ.continuous_extend)
        (hy.comp (continuous_snd.comp γ.continuous_extend))
        (by rw [γ.extend_zero, show z.2 = 0 from hz, h0])
        (by rw [γ.extend_one, show w.2 = 1 from hw, h1])
      refine hγ ⟨s, hs⟩ ?_
      rw [← γ.extend_extends' ⟨s, hs⟩]
      exact h
    -- the two maps on the complex of cells times the interval
    let G : (Cell d n → ℝ) → ℝ → Fin n → Fin (d - 2) → ℝ := fun q s i =>
      if h : Function.Injective (cellPoint q) then g (P (c s) ⟨cellPoint q, h⟩ i) else 0
    let φ : (Cell d n → ℝ) → ℝ → Fin n → ℝ := fun q s i =>
      if h : Function.Injective (cellPoint q) then signedInfDist (A i) S (⟨cellPoint q, h⟩, s)
      else 0
    have hG : ∀ {q : Cell d n → ℝ} (h : Function.Injective (cellPoint q)) (s : ℝ) (i : Fin n),
        G q s i = g (P (c s) ⟨cellPoint q, h⟩ i) := fun h s i => dite_eq_left h
    have hφ : ∀ {q : Cell d n → ℝ} (h : Function.Injective (cellPoint q)) (s : ℝ) (i : Fin n),
        φ q s i = signedInfDist (A i) S (⟨cellPoint q, h⟩, s) := fun h s i => dite_eq_left h
    have hq : Continuous fun p : ↥(Realization (cellComplex d n) ×ˢ Icc (0 : ℝ) 1) =>
        ((⟨cellPoint p.1.1, injective_cellPoint p.2.1⟩ : Sites d n), p.1.2) :=
      ((continuous_cellPoint.comp (by fun_prop)).subtype_mk _).prodMk (by fun_prop)
    have hsites : ∀ (σ : Equiv.Perm (Fin n)) {q : Cell d n → ℝ}
        (h : Function.Injective (cellPoint q))
        (h' : Function.Injective (cellPoint (AKS.pAct σ q))),
        (⟨cellPoint (AKS.pAct σ q), h'⟩ : Sites d n) = permuteSites σ ⟨cellPoint q, h⟩ :=
      fun σ q h h' => Subtype.ext (cellPoint_pAct σ q)
    have hinv : ∀ (σ : Equiv.Perm (Fin n)) {q : Cell d n → ℝ}, Function.Injective (cellPoint q) →
        Function.Injective (cellPoint (AKS.pAct σ q)) := fun σ q h => by
      rw [cellPoint_pAct]
      exact h.comp σ.symm.injective
    have key : ∃ q ∈ Realization (cellComplex d n), ∃ s ∈ Icc (0 : ℝ) 1,
        (∀ i j, G q s i = G q s j) ∧ φ q s = 0 := by
      refine hZ G φ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_pi fun i => ((hg.comp (hPc i)).comp hq).congr fun p => ?_
        exact (hG (injective_cellPoint p.2.1) _ _).symm
      · rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_pi fun i => ((continuous_signedInfDist (S := S) (hA i)).comp hq).congr
          fun p => ?_
        exact (hφ (injective_cellPoint p.2.1) _ _).symm
      · intro σ q hqR s _
        have hqi := injective_cellPoint hqR
        funext i
        rw [hG (hinv σ hqi), hsites σ hqi, hPe]
        exact (hG hqi s _).symm
      · intro σ q hqR s _
        have hqi := injective_cellPoint hqR
        funext i
        rw [hφ (hinv σ hqi), hsites σ hqi]
        refine (signedInfDist_isometryEquiv (A := A (σ⁻¹ i)) (S := S) (permuteSitesIsometry σ)
          (fun z => ?_) (fun z => Iff.rfl) (⟨cellPoint q, hqi⟩, s)).trans (hφ hqi s _).symm
        change (P (c z.2) (permuteSites σ z.1) i, y z.2) ∈ Y ↔ _
        rw [hPe]
        rfl
      · intro q hqR i
        have hqi := injective_cellPoint hqR
        rw [hφ hqi]
        refine signedInfDist_neg (hA i) (hne i ⟨cellPoint q, hqi⟩) rfl fun h => ?_
        have h4 := (hY.lt_and_lt _ h).1
        simp [h0] at h4
      · intro q hqR i
        have hqi := injective_cellPoint hqR
        rw [hφ hqi]
        refine signedInfDist_pos (hA i) (hne i ⟨cellPoint q, hqi⟩) (hsep i) rfl fun h => ?_
        have h4 := (hY.lt_and_lt _ h).2
        simp [h1] at h4
    obtain ⟨q, hqR, s, hs, h2, h3⟩ := key
    have hqi := injective_cellPoint hqR
    refine ⟨s, hs, ⟨cellPoint q, hqi⟩, ⟨q, hqR, rfl⟩, fun i => ?_, fun i j => ?_⟩
    · have h4 : φ q s i = 0 := by rw [h3, Pi.zero_apply]
      rw [hφ hqi] at h4
      exact (signedInfDist_eq_zero_iff (hA i) (hne i ⟨cellPoint q, hqi⟩)).1 h4
    · rw [← hG hqi, ← hG hqi, h2 i j]

end Step

end TopComb.ConvexEquipartitions
