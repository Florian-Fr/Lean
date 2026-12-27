module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Topology.Order.DenselyOrdered
public import TopComb.Arrangement.FaceCounts.Perturbation
public import TopComb.Arrangement.Levels.Basic

/-!
# Perturbations that preserve the levels of the faces

Every arrangement `f` of nonvertical hyperplanes can be moved into a simple arrangement `g` such
that every face of `f` corresponds to a face of `g` of the same dimension and of the same level, and
different faces of `f` correspond to different faces of `g`. So for every `j` and `k` simple
arrangements have the largest number of `j`-faces of level at most `k`, and also of level exactly
`k`.

The hyperplanes are moved one after the other. The hyperplane `f i = 0` is raised a little, and it
is tilted much less, in a generic direction. Let `F` be a face of the arrangement. If `F` does not
lie on the hyperplane, then `F` is on the same side of the moved hyperplane. If `F` lies on the
hyperplane and the hyperplane contains the intersection of the other hyperplanes through `F`, then
`F` is afterwards strictly below the hyperplane, and its level is the same. In the remaining case
the moved hyperplanes through `F` meet in a flat of the same dimension close to `F`.

## Main results

* `AffineArrangement.exists_simple_perturbation_level`: the perturbation. In addition it does not
  change the levels of finitely many given points.
* `AffineArrangement.exists_simple_forall_ncard_faces_level_le`: simple arrangements have the
  largest numbers of faces of given dimension and level.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.3.
-/

@[expose] public section

open Module Filter Topology

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {f g : ι → V →ᵃ[K] K} {u : V} {σ : ι → SignType} {i : ι}

/-! ### Moving one hyperplane -/

/-- For finitely many vectors `w j ≠ 0`, finitely many points and a number `a ≠ 0` there is an
affine form whose linear part does not vanish at the vectors `w j`, and whose values at the points
have the sign opposite to `a`. -/
private theorem exists_form {J : Type*} [Finite J] (w : J → V)
    (hw : ∀ j, w j ≠ 0) (Y : Finset V) {a : K} (ha : a ≠ 0) :
    ∃ h : V →ᵃ[K] K, (∀ j, h.linear (w j) ≠ 0) ∧ ∀ y ∈ Y, h y * a < 0 := by
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) w hw
  classical
  obtain ⟨c, hc⟩ := Finset.exists_le (Y.image fun y => φ y * a / (a * a))
  refine ⟨φ.toAffineMap - AffineMap.const K V ((c + 1) * a), fun j => by simpa using hφ j,
    fun y hy => ?_⟩
  have ha' : 0 < a * a := mul_self_pos.2 ha
  have h1 := (div_le_iff₀ ha').1 (hc _ (Finset.mem_image_of_mem _ hy))
  have h2 : (φ.toAffineMap - AffineMap.const K V ((c + 1) * a)) y = φ y - (c + 1) * a := by simp
  rw [h2]
  linarith

section OneStep

variable [DecidableEq ι] [Fintype ι] {h : V →ᵃ[K] K}

variable (f i h) in
/-- The arrangement in which the form `f i` is replaced by `f i + t • h`. -/
private def moved (t : K) : ι → V →ᵃ[K] K := Function.update f i (f i + t • h)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private theorem moved_self (t : K) (x : V) : moved f i h t i x = f i x + t * h x := by
  simp [moved]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private theorem moved_linear_self (t : K) (x : V) :
    (moved f i h t i).linear x = (f i).linear x + t * h.linear x := by
  simp [moved]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private theorem moved_of_ne (t : K) {j : ι} (hj : j ≠ i) : moved f i h t j = f j :=
  Function.update_of_ne hj _ _

variable [TopologicalSpace K] [OrderTopology K]

omit [Fintype ι] in
private theorem eventually_sign_add {a : K} (ha : a ≠ 0) (b : K) :
    ∀ᶠ t in 𝓝[>] (0 : K), SignType.sign (a + t * b) = SignType.sign a := by
  obtain ⟨ε, hε, h⟩ := exists_pos_sign_add ha b
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht
  exact h t (by rw [abs_of_pos ht.1]; exact ht.2)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [Fintype ι] in
private theorem flat_moved {t : K} {T : Finset ι} (hT : i ∉ T) :
    flat (moved f i h t) ⊤ T = flat f ⊤ T := by
  ext x
  rw [mem_flat, mem_flat]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [moved_of_ne t (ne_of_mem_of_not_mem hj hT)]

/-- **Raising one hyperplane.** Let `x` be a point such that `h x` and the slope of `f i` have
opposite signs. For all small `t > 0` the face of `x` corresponds to a face of the arrangement in
which `f i` is replaced by `f i + t • h`, with the same dimension and the same level. -/
private theorem eventually_exists_lift [FiniteDimensional K V] (hu : IsNonvertical f u) {x : V}
    (hx : f i x = 0 → h x * (f i).linear u < 0) :
    ∀ᶠ t in 𝓝[>] (0 : K), ∃ τ ∈ faces (moved f i h t), IsFaceLift f (signVector f x) τ ∧
      faceDim (moved f i h t) τ = faceDim f (signVector f x) ∧
        faceLevel (moved f i h t) u τ = faceLevel f u (signVector f x) := by
  have hsl : ∀ᶠ t in 𝓝[>] (0 : K), ∀ j, SignType.sign ((moved f i h t j).linear u) =
      SignType.sign ((f j).linear u) := by
    filter_upwards [eventually_sign_add (hu i) (h.linear u)] with t ht j
    by_cases hj : j = i
    · rw [hj, moved_linear_self, ht]
    · rw [moved_of_ne t hj]
  -- a face with the same sign vector has the same level
  have hlev : ∀ t, (∀ j, SignType.sign ((moved f i h t j).linear u) =
      SignType.sign ((f j).linear u)) → ∀ σ, faceLevel (moved f i h t) u σ = faceLevel f u σ :=
    fun t ht σ => by simp only [faceLevel, ht]
  by_cases hi : f i x = 0
  swap
  · -- the point is not on the hyperplane
    filter_upwards [hsl, eventually_sign_add hi (h x)] with t h1 h2
    have h3 : signVector (moved f i h t) x = signVector f x := funext fun j => by
      by_cases hj : j = i
      · rw [signVector, hj, moved_self, h2, signVector]
      · rw [signVector, moved_of_ne t hj, signVector]
    refine ⟨signVector f x, ⟨x, h3⟩, ⟨fun _ _ => rfl, rfl⟩, ?_, hlev t h1 _⟩
    rw [faceDim, faceDim, faceSpan, faceSpan, flat_moved]
    rwa [Finset.mem_filter_univ, signVector_eq_zero_iff]
  set Z := Finset.univ.filter fun j => signVector f x j = 0 with hZ
  have hiZ : i ∈ Z := by rwa [hZ, Finset.mem_filter_univ, signVector_eq_zero_iff]
  have hxZ : x ∈ flat f ⊤ (Z.erase i) := mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun j hj => by
    simpa [hZ, signVector_eq_zero_iff] using (Finset.mem_erase.1 hj).2⟩
  have hZi : ∀ g : ι → V →ᵃ[K] K, flat g ⊤ Z = flat g ⊤ (Z.erase i) ⊓ hyperplane (g i) :=
    fun g => by rw [flat_inf_hyperplane, Finset.insert_erase hiZ]
  by_cases hdep : flat f ⊤ (Z.erase i) ≤ hyperplane (f i)
  · -- the hyperplane contains the intersection of the others: the point stays below it
    filter_upwards [hsl, self_mem_nhdsWithin] with t h1 (ht : 0 < t)
    have h2 := hx hi
    have hx0 : h x ≠ 0 := fun h0 => by simp [h0] at h2
    have h3 : signVector (moved f i h t) x i = SignType.sign (h x) := by
      rw [signVector, moved_self, hi, zero_add, sign_mul, sign_pos ht, one_mul]
    have h3' : ∀ j ≠ i, signVector (moved f i h t) x j = signVector f x j := fun j hj => by
      rw [signVector, moved_of_ne t hj, signVector]
    have h4 : (Finset.univ.filter fun j => signVector (moved f i h t) x j = 0) = Z.erase i := by
      ext j
      rw [Finset.mem_filter_univ, Finset.mem_erase, hZ, Finset.mem_filter_univ]
      by_cases hj : j = i
      · rw [hj, h3, sign_eq_zero_iff]
        simp [hx0]
      · rw [h3' j hj]
        simp [hj]
    have h5 : flat f ⊤ Z = flat f ⊤ (Z.erase i) := by rw [hZi f, inf_eq_left.2 hdep]
    refine ⟨_, ⟨x, rfl⟩, ⟨fun j hj => h3' j fun h => hj ?_, ?_⟩, ?_, ?_⟩
    · rw [h, signVector_eq_zero_iff, hi]
    · rw [faceSpan, h4, faceSpan, ← hZ, h5]
    · rw [faceDim, faceDim, faceSpan, faceSpan, h4, ← hZ, h5, flat_moved (Finset.notMem_erase i Z)]
    · rw [hlev t h1, faceLevel, faceLevel]
      congr 1
      ext j
      rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
      by_cases hj : j = i
      · rw [hj, h3, signVector, hi, sign_zero]
        refine iff_of_false (fun h => ?_) (by simp)
        rw [← mul_pos_iff_sign] at h
        exact lt_asymm h h2
      · rw [h3' j hj]
  · -- the hyperplane cuts the intersection of the others: move the point into the hyperplane
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (flat f ⊤ (Z.erase i)).direction, (f i).linear v ≠ 0 :=
      exists_linear_ne_zero (AffineSubspace.mem_inf_iff _ _ _ |>.2 ⟨hxZ, mem_hyperplane.2 hi⟩) hdep
    have hvZ := ((mem_direction_flat hxZ).1 hv).2
    obtain ⟨ε, hε, hε'⟩ := exists_pos_signsOn (f := f) (s := Zᶜ) (x := x) (fun j hj => by
      rwa [hZ, Finset.mem_compl, Finset.mem_filter_univ, signVector_eq_zero_iff] at hj) v
    have hc : Tendsto (fun t => -(t * h x) / ((f i).linear v + t * h.linear v)) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun t => -(t * h x) / ((f i).linear v + t * h.linear v)) (0 : K) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hv0)
      have h1 := this.tendsto
      simp only [zero_mul, neg_zero, zero_div] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hc' : ∀ᶠ t in 𝓝[>] (0 : K),
        |-(t * h x) / ((f i).linear v + t * h.linear v)| ≤ ε :=
      (hc.abs.eventually (ge_mem_nhds (by simpa using hε)))
    filter_upwards [hsl, hc', eventually_sign_add hv0 (h.linear v)] with t h1 h2 h3
    set c := -(t * h x) / ((f i).linear v + t * h.linear v) with hcdef
    have h4 : (f i).linear v + t * h.linear v ≠ 0 := fun h0 => by
      rw [h0, sign_zero, eq_comm, sign_eq_zero_iff] at h3
      exact hv0 h3
    have h5 : moved f i h t i (x + c • v) = 0 := by
      rw [map_add_smul, moved_self, moved_linear_self, hi, hcdef, div_mul_cancel₀ _ h4]
      ring
    have h6 : signVector (moved f i h t) (x + c • v) = signVector f x := funext fun j => by
      by_cases hj : j = i
      · rw [hj, signVector_eq_zero_iff.2 h5, signVector_eq_zero_iff.2 hi]
      · rw [signVector, moved_of_ne t hj]
        by_cases hjZ : j ∈ Z
        · have h7 : f j x = 0 := by simpa [hZ, signVector_eq_zero_iff] using hjZ
          rw [map_add_smul, hvZ j (Finset.mem_erase.2 ⟨hj, hjZ⟩), mul_zero, add_zero, signVector]
        · exact signsOn_eq_iff.1 (hε' c h2) j (Finset.mem_compl.2 hjZ)
    refine ⟨signVector f x, ⟨_, h6⟩, ⟨fun _ _ => rfl, rfl⟩, ?_, hlev t h1 _⟩
    have h8 : x + c • v ∈ flat f ⊤ (Z.erase i) := add_smul_mem hxZ hv c
    have h9 := finrank_direction_inf_hyperplane (E := flat f ⊤ (Z.erase i)) (g := f i)
      (AffineSubspace.mem_inf_iff _ _ _ |>.2 ⟨hxZ, mem_hyperplane.2 hi⟩) hdep
    have h10 := finrank_direction_inf_hyperplane (E := flat f ⊤ (Z.erase i))
      (g := moved f i h t i) (AffineSubspace.mem_inf_iff _ _ _ |>.2 ⟨h8, mem_hyperplane.2 h5⟩)
      fun h11 => h4 (by
        rw [← moved_linear_self]
        have h12 := mem_hyperplane.1 (h11 (add_smul_mem h8 hv 1))
        rwa [map_add_smul, h5, zero_add, one_mul] at h12)
    rw [faceDim, faceDim, faceSpan, faceSpan, ← hZ, hZi, hZi, flat_moved (Finset.notMem_erase i Z)]
    omega

private theorem eventually_add_mul_ne_zero (a : K) {b : K} (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : K), a + t * b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [ha, zero_add]
    exact mul_ne_zero ht.ne' hb
  · filter_upwards [eventually_sign_add ha b] with t ht h0
    rw [h0, sign_zero, eq_comm, sign_eq_zero_iff] at ht
    exact ha ht

end OneStep

/-- The hyperplanes with indices in `P` are in general position. -/
private def GeneralPositionOn (f : ι → V →ᵃ[K] K) (P : Finset ι) : Prop :=
  ∀ t ⊆ P, (t.card ≤ finrank K V → (flat f ⊤ t : Set V).Nonempty ∧
    finrank K (flat f ⊤ t).direction + t.card = finrank K V) ∧
      (finrank K V < t.card → ¬(flat f ⊤ t : Set V).Nonempty)

/-- The relation between an arrangement `f` and a perturbation `g`: all faces have lifts with the
same dimension and level, and the hyperplanes through the points of `Y` are raised. -/
private structure Lifts [Fintype ι] (u : V) (Y : Finset V) (f g : ι → V →ᵃ[K] K) : Prop where
  slope : ∀ i, SignType.sign ((g i).linear u) = SignType.sign ((f i).linear u)
  exists_map : ∃ Φ : (ι → SignType) → ι → SignType, Set.MapsTo Φ (faces f) (faces g) ∧
    Set.InjOn Φ (faces f) ∧ ∀ σ ∈ faces f, faceDim g (Φ σ) = faceDim f σ ∧
      faceLevel g u (Φ σ) = faceLevel f u σ

/-- One step of the perturbation. -/
private theorem exists_step [Fintype ι] [DecidableEq ι] [FiniteDimensional K V]
    (hu : IsNonvertical f u) {P : Finset ι} (hP : GeneralPositionOn f P)
    (Y : Finset V) : ∃ g : ι → V →ᵃ[K] K, Lifts u Y f g ∧ GeneralPositionOn g (insert i P) ∧
      (∀ j ≠ i, g j = f j) ∧ ∀ y ∈ Y, (f i y ≠ 0 → SignType.sign (g i y) = SignType.sign (f i y)) ∧
        (f i y = 0 → g i y * (g i).linear u < 0) := by
  let _ : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  have := Classical.decEq V
  have : Fintype (faces f) := finite_faces.fintype
  have h1 : ∀ t : {t : Finset ι // t ⊆ P ∧ t.card < finrank K V},
      ∃ v ∈ (flat f ⊤ t.1).direction, v ≠ 0 := fun ⟨t, ht, hc⟩ => by
    have h2 := ((hP t ht).1 hc.le).2
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    rw [h, finrank_bot] at h2
    omega
  choose w hw hw0 using h1
  have h2 : ∀ t : {t : Finset ι // t ⊆ P ∧ t.card = finrank K V}, ∃ x, x ∈ flat f ⊤ t.1 :=
    fun ⟨t, ht, hc⟩ => ((hP t ht).1 hc.le).1
  choose z hz using h2
  choose x hx using fun σ : faces f => σ.2
  obtain ⟨h, hh1, hh2⟩ := exists_form w hw0
    (Finset.univ.image x ∪ Finset.univ.image z ∪ Y) (hu i)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ σ ∈ faces f, ∃ τ ∈ faces (moved f i h t), IsFaceLift f σ τ ∧
      faceDim (moved f i h t) τ = faceDim f σ ∧
        faceLevel (moved f i h t) u τ = faceLevel f u σ := by
    refine (finite_faces (f := f)).eventually_all.2 fun σ hσ => ?_
    have h4 := eventually_exists_lift (h := h) (i := i) hu (x := x ⟨σ, hσ⟩) fun _ => hh2 _ (by simp)
    rwa [hx ⟨σ, hσ⟩] at h4
  have h5 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ s, (moved f i h t i).linear (w s) ≠ 0 :=
    eventually_all.2 fun s => by
      filter_upwards [eventually_add_mul_ne_zero ((f i).linear (w s)) (hh1 s)] with t ht
      rwa [moved_linear_self]
  have h6 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ s, moved f i h t i (z s) ≠ 0 :=
    eventually_all.2 fun s => by
      have h7 : h (z s) ≠ 0 := fun h0 => by
        have := hh2 (z s) (by simp)
        simp [h0] at this
      filter_upwards [eventually_add_mul_ne_zero (f i (z s)) h7] with t ht
      rwa [moved_self]
  have h8 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ y ∈ Y, f i y ≠ 0 →
      SignType.sign (moved f i h t i y) = SignType.sign (f i y) :=
    (Finset.eventually_all Y).2 fun y hy => by
      by_cases h0 : f i y = 0
      · exact Eventually.of_forall fun t h => absurd h0 h
      · filter_upwards [eventually_sign_add h0 (h y)] with t ht _
        rwa [moved_self]
  obtain ⟨t, h3, h5, h6, h8, hsl, ht⟩ := (h3.and (h5.and (h6.and (h8.and
    ((eventually_sign_add (hu i) (h.linear u)).and self_mem_nhdsWithin))))).exists
  have ht : 0 < t := ht
  have hsl' : ∀ j, SignType.sign ((moved f i h t j).linear u) = SignType.sign ((f j).linear u) :=
    fun j => by
      by_cases hj : j = i
      · rw [hj, moved_linear_self, hsl]
      · rw [moved_of_ne t hj]
  refine ⟨moved f i h t, ⟨hsl', ?_⟩, ?_, fun j hj => moved_of_ne t hj, fun y hy => ⟨h8 y hy, ?_⟩⟩
  · choose! Φ hΦ1 hΦ2 hΦ3 using h3
    exact ⟨Φ, hΦ1, fun σ hσ σ' hσ' he => (hΦ2 σ hσ).eq (he ▸ hΦ2 σ' hσ') hσ hσ', hΦ3⟩
  · intro s hs
    by_cases his : i ∈ s
    swap
    · rw [flat_moved his]
      exact hP s ((Finset.subset_insert_iff_of_notMem his).1 hs)
    have hs' : s.erase i ⊆ P := Finset.subset_insert_iff.1 hs
    have hc : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one his
    have hfl : flat (moved f i h t) ⊤ s = flat f ⊤ (s.erase i) ⊓ hyperplane (moved f i h t i) := by
      conv_lhs => rw [← Finset.insert_erase his]
      rw [← flat_inf_hyperplane, flat_moved (Finset.notMem_erase i s)]
    constructor
    · intro hsd
      obtain ⟨⟨y, hy⟩, hdim⟩ := (hP _ hs').1 (by omega)
      have hw1 := hw ⟨s.erase i, hs', by omega⟩
      have hw2 := h5 ⟨s.erase i, hs', by omega⟩
      set v := w ⟨s.erase i, hs', by omega⟩
      have hy1 : y + (-(moved f i h t i y) / (moved f i h t i).linear v) • v ∈
          flat f ⊤ (s.erase i) ⊓ hyperplane (moved f i h t i) := by
        refine (AffineSubspace.mem_inf_iff _ _ _).2 ⟨add_smul_mem hy hw1 _, mem_hyperplane.2 ?_⟩
        rw [map_add_smul, div_mul_cancel₀ _ hw2, add_neg_cancel]
      refine ⟨⟨_, hfl ▸ hy1⟩, ?_⟩
      have h9 := finrank_direction_inf_hyperplane hy1 fun h10 => hw2 (by
        have h11 := mem_hyperplane.1 (h10 ((AffineSubspace.mem_inf_iff _ _ _).1 hy1).1)
        have h12 := mem_hyperplane.1 (h10 (add_smul_mem
          ((AffineSubspace.mem_inf_iff _ _ _).1 hy1).1 hw1 1))
        rwa [map_add_smul, h11, zero_add, one_mul] at h12)
      rw [hfl]
      omega
    · rintro hsd ⟨y, hy⟩
      rw [SetLike.mem_coe, hfl, AffineSubspace.mem_inf_iff, mem_hyperplane] at hy
      rcases (show finrank K V ≤ (s.erase i).card by omega).eq_or_lt with h9 | h9
      · have h10 := ((hP _ hs').1 h9.ge).2
        have h11 := AffineSubspace.vsub_mem_direction hy.1 (hz ⟨s.erase i, hs', h9.symm⟩)
        rw [Submodule.finrank_eq_zero.1 (show finrank K (flat f ⊤ (s.erase i)).direction = 0 by
          omega), Submodule.mem_bot, vsub_eq_zero_iff_eq] at h11
        exact h6 ⟨s.erase i, hs', h9.symm⟩ (h11 ▸ hy.2)
      · exact (hP _ hs').2 h9 ⟨y, hy.1⟩
  · intro h0
    have h9 := hh2 y (by simp [hy])
    have h10 : h y * (moved f i h t i).linear u < 0 := by
      rcases lt_or_gt_of_ne (hu i) with h | h
      · rw [sign_neg h, sign_eq_neg_one_iff, ← moved_linear_self] at hsl
        exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left h9 h.le) hsl
      · rw [sign_pos h, sign_eq_one_iff, ← moved_linear_self] at hsl
        exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left h9 h.le) hsl
    rw [moved_self, h0, zero_add, mul_assoc]
    exact mul_neg_of_pos_of_neg ht h10

/-- **Perturbation into a simple arrangement with the same levels.** For every arrangement `f` of
nonvertical hyperplanes there is a simple arrangement `g` of nonvertical hyperplanes and an
injective map from the faces of `f` to the faces of `g` that preserves the dimensions and the
levels. For a given finite set `Y` of points, `g` can be chosen such that the points of `Y` that do
not lie on `f i = 0` are on the same side of `g i = 0`, and the points of `Y` on `f i = 0` lie
strictly below `g i = 0`. -/
theorem exists_simple_perturbation_level [Fintype ι] [FiniteDimensional K V]
    (hu : IsNonvertical f u) (Y : Finset V) : ∃ g : ι → V →ᵃ[K] K,
      IsGeneralPosition g ∧ IsNonvertical g u ∧
      (∀ i, SignType.sign ((g i).linear u) = SignType.sign ((f i).linear u)) ∧
      (∃ Φ : (ι → SignType) → ι → SignType, Set.MapsTo Φ (faces f) (faces g) ∧
        Set.InjOn Φ (faces f) ∧ ∀ σ ∈ faces f, faceDim g (Φ σ) = faceDim f σ ∧
          faceLevel g u (Φ σ) = faceLevel f u σ) ∧
      ∀ i, ∀ y ∈ Y, (f i y ≠ 0 → SignType.sign (g i y) = SignType.sign (f i y)) ∧
        (f i y = 0 → g i y * (g i).linear u < 0) := by
  classical
  have key : ∀ P : Finset ι, ∃ g : ι → V →ᵃ[K] K, Lifts u Y f g ∧ GeneralPositionOn g P ∧
      (∀ i ∉ P, g i = f i) ∧ ∀ i ∈ P, ∀ y ∈ Y,
        (f i y ≠ 0 → SignType.sign (g i y) = SignType.sign (f i y)) ∧
          (f i y = 0 → g i y * (g i).linear u < 0) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      refine ⟨f, ⟨fun _ => rfl, id, fun _ h => h, fun _ _ _ _ h => h, fun _ _ => ⟨rfl, rfl⟩⟩,
        fun t ht => ?_, fun _ _ => rfl, by simp⟩
      rw [Finset.subset_empty.1 ht, flat_empty]
      refine ⟨fun _ => ⟨⟨0, trivial⟩, ?_⟩, fun h => ?_⟩
      · rw [AffineSubspace.direction_top, finrank_top, Finset.card_empty, add_zero]
      · simp at h
    | insert i P hi ih =>
      obtain ⟨g, ⟨h1, Φ, h2, h3, h4⟩, h5, h6, h7⟩ := ih
      have hg : IsNonvertical g u := fun j h0 => hu j (by
        rw [← sign_eq_zero_iff, ← h1, h0, sign_zero])
      obtain ⟨g', ⟨h1', Φ', h2', h3', h4'⟩, h5', h6', h7'⟩ := exists_step (i := i) hg h5 Y
      refine ⟨g', ⟨fun j => (h1' j).trans (h1 j), Φ' ∘ Φ, h2'.comp h2, h3'.comp h3 h2,
        fun σ hσ => ⟨(h4' _ (h2 hσ)).1.trans (h4 σ hσ).1, (h4' _ (h2 hσ)).2.trans (h4 σ hσ).2⟩⟩,
        h5', fun j hj => ?_, fun j hj => ?_⟩
      · rw [Finset.mem_insert, not_or] at hj
        rw [h6' j hj.1, h6 j hj.2]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [← h6 j hi]
          exact h7'
        · rw [h6' j (ne_of_mem_of_not_mem hj hi)]
          exact h7 j hj
  obtain ⟨g, ⟨h1, h2⟩, h3, -, h4⟩ := key Finset.univ
  exact ⟨g, fun t => h3 t (Finset.subset_univ t), fun j h0 => hu j (by
    rw [← sign_eq_zero_iff, ← h1, h0, sign_zero]), h1, h2, fun i => h4 i (Finset.mem_univ i)⟩

/-- **Simple arrangements maximize the numbers of faces of given level**: for every arrangement `f`
of nonvertical hyperplanes there is a simple arrangement `g` of the same number of nonvertical
hyperplanes such that for every property `p` of the dimension and the level, `g` has at least as
many faces with this property as `f`. -/
theorem exists_simple_forall_ncard_faces_level_le [Fintype ι] [FiniteDimensional K V]
    (hu : IsNonvertical f u) : ∃ g : ι → V →ᵃ[K] K, IsGeneralPosition g ∧ IsNonvertical g u ∧
      ∀ p : ℕ → ℕ → Prop, {σ ∈ faces f | p (faceDim f σ) (faceLevel f u σ)}.ncard ≤
        {σ ∈ faces g | p (faceDim g σ) (faceLevel g u σ)}.ncard := by
  obtain ⟨g, h1, h2, -, ⟨Φ, h3, h4, h5⟩, -⟩ := exists_simple_perturbation_level hu ∅
  refine ⟨g, h1, h2, fun p => Set.ncard_le_ncard_of_injOn Φ (fun σ hσ => ⟨h3 hσ.1, ?_⟩)
    (h4.mono fun _ h => h.1) (Set.toFinite _)⟩
  rw [(h5 σ hσ.1).1, (h5 σ hσ.1).2]
  exact hσ.2

end TopComb.AffineArrangement
