module

public import TopComb.BurnsideRingLie.TorusExtensions
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.LinearModels
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.PrimeDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.TorusHomotopies
public import TopComb.EquivariantHomotopy.TorusRep.DegreeConstancy

/-!
# Degrees at the closed subgroups with infinite Weyl groups

Let `G` be a compact Lie group and `f : T → T'` a `G`-map between spaces with cell models with the
same dimension function. For each closed subgroup `K` there is a closed subgroup `L` with finite
`WL` such that `K ⊴ L` and `L/K` is a torus. The degrees of `f^K` and `f^L` agree up to sign, and
they are equal if `T = T'`. This is the reduction to the subgroups with finite Weyl group in
T. tom Dieck, *Transformation Groups*, II (10.18)–(10.21).

* `TopComb.HomotopyRep.CellModel.selfDegree_eq_of_isTorusExtension`: the degrees of self-maps;
* `TopComb.HomotopyRep.CellModel.associated_degreeFunction_of_isTorusExtension`: the degrees of
  maps `T → T'`;
* `TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff_all`: the characterization (10.19) of
  the maps with degrees prime to `c`;
* `TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction_all`,
  `TopComb.HomotopyRep.CellModel.exists_inverse_modEq_all`: the theorems (10.20) and (10.21) for all
  closed subgroups.
-/

@[expose] public section

noncomputable section

open Set MulAction
open TopComb.HomotopySphere TopComb.ConeCohomology

namespace TopComb.HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T'] {d : Subgroup G → ℕ}

include hG

/-- **Degrees of self-maps and extensions by tori.** Let `T` have a cell model and let `K ⊴ L` be
closed subgroups such that `L/K` is a torus. For a `G`-map `f : T → T` the degrees of `f^K` and
`f^L` are equal. For `L = G` a torus this is a part of T. tom Dieck, *Transformation Groups*,
II (10.18). -/
theorem CellModel.selfDegree_eq_of_isTorusExtension (M : CellModel G T d) (f : GMap G T T)
    {K L : Subgroup G} (hL : IsClosed (L : Set G)) (h : IsTorusExtension K L) :
    selfDegree d f K = selfDegree d f L := by
  let ρ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) := 1
  let W := RepSphere ρ
  let dW := RepSphere.dim ρ
  have hcW : HasCellModel G W dW := hasCellModel_repSphere hG ρ continuous_snd
  have htriv (g : G) (w : W) : g • w = w := rfl
  have hdW (H : Subgroup G) : dW H = 4 := by
    have h1 : RepSphere.fixedSpace ρ H = ⊤ := eq_top_iff.mpr fun v _ g _ => rfl
    change RepSphere.dim ρ H = 4
    rw [RepSphere.dim, h1, finrank_top, finrank_euclideanSpace_fin]
  let i (H : Subgroup G) : fixedPoints H W ≃ₜ W :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, fun g => htriv g.1 x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hW4 : HasIndex W 4 := by
    obtain ⟨a⟩ := hcW.spheres ⊤
    rw [hdW] at a
    exact ⟨(i ⊤).symm.toHomotopyEquiv.trans a⟩
  obtain ⟨z, hz⟩ := _root_.TopComb.exists_degree_eq hW4 (by norm_num) (selfDegree d f L)
  let z' : GMap G W W := ⟨z, fun g w => by rw [htriv, htriv]⟩
  have hz' (H : Subgroup G) : degree (dW H) (fixedPointsMap z'.1 z'.2 H) = selfDegree d f L := by
    rw [← hz, hdW]
    exact degree_conj 4 (i H).toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)
  let F₀ : GMap G (PairJoin T W) (PairJoin T W) := PairJoin.gmap f GMap.id
  let F₁ : GMap G (PairJoin T W) (PairJoin T W) := PairJoin.gmap GMap.id z'
  have hjoin (u : GMap G T T) (v : GMap G W W) (H : Subgroup G) :
      degree ((d + dW) H) (fixedPointsMap (PairJoin.gmap u v).1 (PairJoin.gmap u v).2 H) =
        degree (d H) (fixedPointsMap u.1 u.2 H) * degree (dW H) (fixedPointsMap v.1 v.2 H) := by
    rw [← degree_map (M.spheres H) (hcW.spheres H)]
    exact degree_conj _ (PairJoin.fixed H).toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)
  have hid {X : Type} [TopologicalSpace X] [MulAction G X] (n : ℕ) (H : Subgroup G) :
      degree n (fixedPointsMap (GMap.id : GMap G X X).1 (GMap.id : GMap G X X).2 H) = 1 :=
    degree_id n
  have hF₀ (H : Subgroup G) :
      degree ((d + dW) H) (fixedPointsMap F₀.1 F₀.2 H) = selfDegree d f H := by
    rw [hjoin, hid, mul_one]
    rfl
  have hF₁ (H : Subgroup G) :
      degree ((d + dW) H) (fixedPointsMap F₁.1 F₁.2 H) = selfDegree d f L := by
    rw [hjoin, hid, one_mul, hz']
  obtain ⟨Z, _, _, ⟨a, b, hab, hba⟩, ⟨U⟩⟩ := (HasCellModel.join hG ⟨T, _, _, .refl _ _, ⟨M⟩⟩ hcW)
  have htop : (fixedPointsMap F₀.1 F₀.2 L).Homotopic (fixedPointsMap F₁.1 F₁.2 L) :=
    homotopic_of_degree_eq (k := (d + dW) L)
      ⟨(PairJoin.fixed L).toHomotopyEquiv.trans ((M.spheres L).join (hcW.spheres L)).some⟩
      (by change 3 ≤ d L + dW L; rw [hdW]; omega) ((hF₀ L).trans (hF₁ L).symm)
  have key := U.homotopic_of_isTorusExtension hG U.spherical hL h (a.comp (F₀.comp b))
    (a.comp (F₁.comp b)) ((ContinuousMap.Homotopic.refl (fixedPointsMap a.1 a.2 L)).comp
      (htop.comp (.refl (fixedPointsMap b.1 b.2 L))))
  have hab' : IsGHomotopic G (b.comp a).1 (GMap.id : GMap G (PairJoin T W) (PairJoin T W)).1 := hab
  have hba' : IsGHomotopic G (a.comp b).1 (GMap.id : GMap G Z Z).1 := hba
  have hconj (F : GMap G (PairJoin T W) (PairJoin T W)) :
      degree ((d + dW) K) (fixedPointsMap F.1 F.2 K) =
        degree ((d + dW) K) (fixedPointsMap (a.comp (F.comp b)).1 (a.comp (F.comp b)).2 K) := by
    refine degree_conj _ ⟨fixedPointsMap a.1 a.2 K, fixedPointsMap b.1 b.2 K, hab'.fixed K,
      hba'.fixed K⟩ _ _ ?_
    exact ((ContinuousMap.Homotopic.refl ((fixedPointsMap a.1 a.2 K).comp
      (fixedPointsMap F.1 F.2 K))).comp (hab'.fixed K)).symm
  rw [← hF₀ K, hconj, degree_homotopic _ key, ← hconj, hF₁]

variable (M : CellModel G T d) (M' : CellModel G T' d) (oT : RepOrientation T d)
  (oT' : RepOrientation T' d)

include M M'

/-- **Inverses modulo `c`** (T. tom Dieck, *Transformation Groups*, II (10.21)), for all closed
subgroups `H`: a `G`-map `f : T → T'` such that `d(f^H)` is prime to `c ≠ 0` for all `H` with finite
`WH` has a `G`-map `h : T' → T` with `d(f^H) d(h^H) ≡ 1 mod c` for all closed subgroups `H`. -/
theorem CellModel.exists_inverse_modEq_all {c : ℕ} (hc : c ≠ 0) (f : GMap G T T')
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsCoprime (degreeFunction oT oT' f H) (c : ℤ)) :
    ∃ h : GMap G T' T, ∀ H : Subgroup G, IsClosed (H : Set G) →
      degreeFunction oT oT' f H * degreeFunction oT' oT h H ≡ 1 [ZMOD c] := by
  obtain ⟨g, hg⟩ := M.exists_inverse_modEq hG M' oT oT' hc f hf
  have := hG.isTopologicalGroup
  have := hG.t2Space
  refine ⟨g, fun H hH => ?_⟩
  obtain ⟨L, hL, hW⟩ := exists_isTorusExtension_finite hG ⟨H, hH⟩
  have h1 (K : Subgroup G) : degreeFunction oT oT' f K * degreeFunction oT' oT g K =
      selfDegree d (g.comp f) K := by
    rw [← degreeFunction_self M.spheres oT, degreeFunction_comp oT oT' oT, mul_comm]
  rw [h1, M.selfDegree_eq_of_isTorusExtension hG _ (K := H) L.isClosed hL, ← h1]
  exact hg _ L.isClosed hW

/-- **Degrees and extensions by tori.** Let `T` and `T'` have cell models with the same dimension
function, and let `K ⊴ L` be closed subgroups such that `L/K` is a torus and `WL` is finite. For a
`G`-map `f : T → T'` the degrees of `f^K` and `f^L` agree up to sign. If `G` is a torus and `L = G`,
this is T. tom Dieck, *Transformation Groups*, II (10.18). -/
theorem CellModel.associated_degreeFunction_of_isTorusExtension (f : GMap G T T')
    {K L : Subgroup G} (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G))
    (h : IsTorusExtension K L) (hW : Finite (NormalizerQuotient L)) :
    Associated (degreeFunction oT oT' f K) (degreeFunction oT oT' f L) := by
  let a := degreeFunction oT oT' f L
  let b := degreeFunction oT oT' f K
  -- a map `g : T' → T` with degrees prime to `c`
  have key {c : ℕ} (hc : c ≠ 0) : ∃ s t : ℤ, IsCoprime s (c : ℤ) ∧ IsCoprime t (c : ℤ) ∧
      a * s = b * t := by
    obtain ⟨g, hg⟩ := M'.exists_isCoprime_degreeFunction hG M oT' oT hc
    obtain ⟨k, hk⟩ := M'.exists_inverse_modEq_all hG M oT' oT hc g hg
    refine ⟨degreeFunction oT' oT g L, degreeFunction oT' oT g K, hg L hL hW, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := (hk K hK).dvd
      exact ⟨degreeFunction oT oT' k K, m, by linear_combination -hm⟩
    · have h1 (H : Subgroup G) : degreeFunction oT oT' f H * degreeFunction oT' oT g H =
          selfDegree d (g.comp f) H := by
        rw [← degreeFunction_self M.spheres oT, degreeFunction_comp oT oT' oT, mul_comm]
      exact (h1 L).trans ((M.selfDegree_eq_of_isTorusExtension hG _ hL h).symm.trans (h1 K).symm)
  change Associated b a
  by_cases h0 : a * b = 0
  · obtain ⟨s, t, hs, ht, he⟩ := key two_ne_zero
    have hne {x : ℤ} (hx : IsCoprime x ((2 : ℕ) : ℤ)) : x ≠ 0 := by
      rintro rfl
      have h1 := isCoprime_zero_left.mp hx
      norm_num [Int.isUnit_iff] at h1
    have h1 : a = 0 ↔ b = 0 := by
      rw [← mul_eq_zero_iff_right (hne hs), he, mul_eq_zero_iff_right (hne ht)]
    rcases mul_eq_zero.mp h0 with h2 | h2
    · rw [h2, h1.mp h2]
    · rw [h2, h1.mpr h2]
  · obtain ⟨s, t, hs, ht, he⟩ := key (c := (a * b).natAbs) (Int.natAbs_ne_zero.mpr h0)
    have hdiv {x : ℤ} (hx : IsCoprime x ((a * b).natAbs : ℤ)) : IsCoprime x (a * b) := by
      exact hx.of_isCoprime_of_dvd_right (Int.dvd_natAbs.mpr dvd_rfl)
    refine associated_of_dvd_dvd ?_ ?_
    · exact (((hdiv hs).of_isCoprime_of_dvd_right (dvd_mul_left b a)).symm).dvd_of_dvd_mul_right
        (Dvd.intro t he.symm)
    · exact (((hdiv ht).of_isCoprime_of_dvd_right (dvd_mul_right a b)).symm).dvd_of_dvd_mul_right
        (Dvd.intro s he)

/-- **Degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.19)). A `G`-map
`f : T → T'` has degrees `d(f^H)` prime to `c` for all closed subgroups `H` if and only if this
holds for the isotropy groups `H` of `T` with finite `WH`. -/
theorem CellModel.isCoprime_degreeFunction_iff_all (f : GMap G T T') (c : ℤ) :
    (∀ H : Subgroup G, IsClosed (H : Set G) → IsCoprime (degreeFunction oT oT' f H) c) ↔
    ∀ x : T, Finite (NormalizerQuotient (stabilizer G x)) →
      IsCoprime (degreeFunction oT oT' f (stabilizer G x)) c := by
  rw [← M.isCoprime_degreeFunction_iff hG M' oT oT' f c]
  have := hG.isTopologicalGroup
  have := hG.t2Space
  refine ⟨fun h H hH _ => h H hH, fun h H hH => ?_⟩
  obtain ⟨L, hL, hW⟩ := exists_isTorusExtension_finite hG ⟨H, hH⟩
  exact (h _ L.isClosed hW).of_isCoprime_of_dvd_left
    (M.associated_degreeFunction_of_isTorusExtension hG M' oT oT' f hH L.isClosed hL hW).dvd

/-- **Maps with degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.20)), for all
closed subgroups: for `c ≠ 0` there is a `G`-map `f : T → T'` such that `d(f^H)` is prime to `c` for
all closed subgroups `H`. -/
theorem CellModel.exists_isCoprime_degreeFunction_all {c : ℕ} (hc : c ≠ 0) :
    ∃ f : GMap G T T', ∀ H : Subgroup G, IsClosed (H : Set G) →
      IsCoprime (degreeFunction oT oT' f H) (c : ℤ) := by
  obtain ⟨f, hf⟩ := M.exists_isCoprime_degreeFunction hG M' oT oT' hc
  exact ⟨f, (M.isCoprime_degreeFunction_iff_all hG M' oT oT' f c).mpr
    ((M.isCoprime_degreeFunction_iff hG M' oT oT' f c).mp hf)⟩

end TopComb.HomotopyRep
