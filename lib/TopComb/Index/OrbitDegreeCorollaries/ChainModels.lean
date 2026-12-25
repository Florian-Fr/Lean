module

public import TopComb.Index.OrbitDegreeCorollaries.GenericVectors
public import TopComb.Index.OrbitDegreeCorollaries.ModelComparison

/-!
# Normal models for a chain of isotropy groups

Let `T` be the representation of a linear chart for the group `L`, let `V` be an orthogonal
representation of `G`, and let `P ⊆ K` be two subgroups which are normal in `L`. A map of the normal
directions for `K` can be obtained as the sum of one for `P` and of an equivariant map from the
orthogonal complement of `T^K` in `T^P` to that of `V^K` in `V^P`. The second map exists if
`dim T^J - dim T^{JK} ≤ dim V^J - dim V^{JK}` for the isotropy groups `J` which contain `P` but not
`K`. For the normal models obtained in this way the coefficients are multiplicative, as in
Corollaries 3.9 and 3.10 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (pp. 52 and 74).

* `TopComb.OrbitDegree.LinearTube.IsNormalMap`: equivariant maps of the normal directions;
* `TopComb.OrbitDegree.LinearTube.exists_isNormalMap_add`: the step from `P` to `K`;
* `TopComb.OrbitDegree.LinearTube.exists_isNormalMap_seq`: the maps for a chain of subgroups;
* `TopComb.OrbitDegree.LinearTube.IsNormalMap.model`: the normal models.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

/-- If the orthogonal projection to `R` preserves `S`, then `S` is the sum of its intersections with
`R` and with the orthogonal complement of `R`. -/
theorem finrank_inf_add_finrank_inf_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S R : Submodule ℝ E)
    (h : ∀ v ∈ S, R.starProjection v ∈ S) :
    finrank ℝ ↥(S ⊓ R) + finrank ℝ ↥(S ⊓ Rᗮ) = finrank ℝ S := by
  rw [← Submodule.finrank_add_inf_finrank_orthogonal (inf_le_left : S ⊓ R ≤ S)]
  suffices h₁ : S ⊓ Rᗮ = (S ⊓ R)ᗮ ⊓ S by rw [h₁]
  ext v
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨Submodule.orthogonal_le inf_le_right h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₂, ?_⟩
    have h₃ := (Submodule.mem_orthogonal _ _).mp h₁ (R.starProjection v)
      ⟨h v h₂, R.starProjection_apply_mem v⟩
    have h₄ := (Submodule.mem_orthogonal _ _).mp (R.sub_starProjection_mem_orthogonal v)
      (R.starProjection v) (R.starProjection_apply_mem v)
    rw [inner_sub_right, h₃, zero_sub, neg_eq_zero, inner_self_eq_zero] at h₄
    have h₅ := R.sub_starProjection_mem_orthogonal v
    rwa [h₄, sub_zero] at h₅

section FixedVec

variable {Q : Type*} {E : Type} [Group Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (θ : Q →* (E ≃ₗᵢ[ℝ] E))

/-- A larger group has fewer fixed vectors. -/
theorem fixedVec_anti {J K : Subgroup Q} (h : J ≤ K) : fixedVec θ K ≤ fixedVec θ J :=
  fun _ hv g hg => hv g (h hg)

/-- The vectors which are fixed by two subgroups are fixed by the subgroup which they generate. -/
theorem fixedVec_inf (J K : Subgroup Q) : fixedVec θ J ⊓ fixedVec θ K = fixedVec θ (J ⊔ K) := by
  refine le_antisymm (fun v hv => ?_) (le_inf (fixedVec_anti θ le_sup_left)
    (fixedVec_anti θ le_sup_right))
  let S : Subgroup Q :=
    { carrier := {g | θ g v = v}
      one_mem' := by
        change θ 1 v = v
        rw [map_one]
        rfl
      mul_mem' := fun {g k} hg hk => by
        change θ (g * k) v = v
        rw [rep_mul_apply, show θ k v = v from hk, show θ g v = v from hg]
      inv_mem' := fun {g} hg => by
        change θ g⁻¹ v = v
        conv_lhs => rw [← show θ g v = v from hg]
        exact rep_inv_apply_self g v }
  exact fun g hg => (sup_le (fun g hg => hv.1 g hg) (fun g hg => hv.2 g hg) : J ⊔ K ≤ S) hg

/-- The fixed vectors of a normal subgroup are an invariant subspace. -/
theorem rep_mem_fixedVec_of_normal {K : Subgroup Q} [K.Normal] (g : Q) {v : E}
    (hv : v ∈ fixedVec θ K) : θ g v ∈ fixedVec θ K := fun k hk => by
  have h₁ := hv _ (‹K.Normal›.conj_mem k hk g⁻¹)
  rw [inv_inv] at h₁
  conv_rhs => rw [← h₁]
  rw [← rep_mul_apply, ← rep_mul_apply]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The orthogonal complement of the fixed vectors of a normal subgroup is invariant. -/
theorem rep_mem_orthogonal_of_normal {K : Subgroup Q} [K.Normal] (g : Q) {v : E}
    (hv : v ∈ (fixedVec θ K)ᗮ) : θ g v ∈ (fixedVec θ K)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← rep_apply_inv_self (ρ := θ) g u, LinearIsometryEquiv.inner_map_map]
  exact hv _ (rep_mem_fixedVec_of_normal θ g⁻¹ hu)

/-- The dimension of the part of `E^J` which is orthogonal to `E^K`, for a normal subgroup `K`. -/
theorem finrank_fixedVec_inf_orthogonal [FiniteDimensional ℝ E] {J K : Subgroup Q} [K.Normal] :
    finrank ℝ (fixedVec θ (J ⊔ K)) + finrank ℝ ↥(fixedVec θ J ⊓ (fixedVec θ K)ᗮ) =
      finrank ℝ (fixedVec θ J) := by
  rw [← fixedVec_inf]
  refine finrank_inf_add_finrank_inf_orthogonal _ _ fun v hv g hg => ?_
  have h₁ := starProjection_invariant θ (fixedVec θ K)
    (fun g _ hv => rep_mem_fixedVec_of_normal θ g hv) g v
  rw [hv g hg] at h₁
  exact h₁.symm

end FixedVec

/-! ### Maps of the normal directions -/

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : Subgroup G} {a : M}

/-- **Maps of the normal directions for a subgroup `K` of `L`** which are equivariant for `L`: maps
from `T` to the orthogonal complement of `V^K` which depend on the component orthogonal to `T^K`
only, and vanish only on `T^K`. -/
structure LinearTube.IsNormalMap (τ : LinearTube M T L a) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (K : Subgroup L)
    (c : C(T, V)) : Prop where
  equivariant : ∀ (l : L) t, c (τ.rep l t) = ρ l (c t)
  mem : ∀ t, c t ∈ (fixedVec (ρ.comp L.subtype) K)ᗮ
  add : ∀ t, ∀ u ∈ fixedVec τ.rep K, c (t + u) = c t
  mem_of_eq_zero : ∀ t, c t = 0 → t ∈ fixedVec τ.rep K

variable {τ : LinearTube M T L a} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

theorem LinearTube.IsNormalMap.apply_eq_zero {K : Subgroup L} {c : C(T, V)}
    (hc : τ.IsNormalMap ρ K c) {t : T} (ht : t ∈ fixedVec τ.rep K) : c t = 0 := by
  have h₀ : c 0 = 0 := by
    refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint
      (fixedVec (ρ.comp L.subtype) K)) _ (fun k _ => ?_) (hc.mem 0)
    have := hc.equivariant k 0
    rw [map_zero] at this
    exact this.symm
  rw [← zero_add t, hc.add 0 t ht, h₀]

/-- The zero map is a map of the normal directions for the trivial group. -/
theorem LinearTube.isNormalMap_bot (τ : LinearTube M T L a) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    τ.IsNormalMap ρ ⊥ 0 where
  equivariant l _ := (map_zero (ρ l)).symm
  mem _ := zero_mem _
  add _ _ _ := rfl
  mem_of_eq_zero t _ g hg := by
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl

variable [FiniteDimensional ℝ T] [FiniteDimensional ℝ V]

/-- **The step from `P` to `K`.** Let `P ⊆ K` be normal subgroups of the finite group `L`, and let
`dim T^J - dim T^{JK} ≤ dim V^J - dim V^{JK}` for the isotropy groups `J` of vectors of `T` which
contain `P` but not `K`. The sum of a map of the normal directions for `P` and of an equivariant map
which depends on the component in `T^P` only is a map of the normal directions for `K`. -/
theorem LinearTube.exists_isNormalMap_add [Finite L] {P K : Subgroup L} [P.Normal] [K.Normal]
    (hPK : P ≤ K) (h : ∀ (t : T) (J : Subgroup L), (∀ l, l ∈ J ↔ τ.rep l t = t) → P ≤ J → ¬ K ≤ J →
      finrank ℝ (fixedVec τ.rep J) + finrank ℝ (fixedVec (ρ.comp L.subtype) (J ⊔ K)) ≤
        finrank ℝ (fixedVec (ρ.comp L.subtype) J) + finrank ℝ (fixedVec τ.rep (J ⊔ K)))
    {c : C(T, V)} (hc : τ.IsNormalMap ρ P c) :
    ∃ c' : C(T, V), τ.IsNormalMap ρ K c' ∧
      ∀ t, c' t = c' ((fixedVec τ.rep P).starProjection t) + c t := by
  let η : L →* (V ≃ₗᵢ[ℝ] V) := ρ.comp L.subtype
  let W : Submodule ℝ T := fixedVec τ.rep P ⊓ (fixedVec τ.rep K)ᗮ
  let U : Submodule ℝ V := fixedVec η P ⊓ (fixedVec η K)ᗮ
  obtain ⟨b, hb, hbU, hbadd, hb0, -⟩ := exists_equivariant_map_of_finrank_le τ.rep η (W := W)
    (U := U) (fun g _ hv => ⟨rep_mem_fixedVec_of_normal _ g hv.1,
      rep_mem_orthogonal_of_normal _ g hv.2⟩) (fun g _ hv => ⟨rep_mem_fixedVec_of_normal _ g hv.1,
        rep_mem_orthogonal_of_normal _ g hv.2⟩) fun t ht ht0 J hJ => by
      have hPJ : P ≤ J := fun g hg => (hJ g).mpr (ht.1 g hg)
      have hKJ : ¬ K ≤ J := fun hKJ => ht0 (Submodule.disjoint_def.mp
        (Submodule.orthogonal_disjoint _) t (fun g hg => (hJ g).mp (hKJ hg)) ht.2)
      have h₁ : W ⊓ fixedVec τ.rep J = fixedVec τ.rep J ⊓ (fixedVec τ.rep K)ᗮ := by
        have := fixedVec_anti τ.rep hPJ
        ext v
        exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨this hv.1, hv.2⟩, hv.1⟩⟩
      have h₂ : U ⊓ fixedVec η J = fixedVec η J ⊓ (fixedVec η K)ᗮ := by
        have := fixedVec_anti η hPJ
        ext v
        exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨this hv.1, hv.2⟩, hv.1⟩⟩
      rw [h₁, h₂]
      have h₃ := finrank_fixedVec_inf_orthogonal τ.rep (J := J) (K := K)
      have h₄ := finrank_fixedVec_inf_orthogonal η (J := J) (K := K)
      have h₅ := h t J hJ hPJ hKJ
      change _ + finrank ℝ (fixedVec η (J ⊔ K)) ≤ finrank ℝ (fixedVec η J) + _ at h₅
      omega
  have hT : fixedVec τ.rep K ≤ fixedVec τ.rep P := fixedVec_anti _ hPK
  have hV : fixedVec η K ≤ fixedVec η P := fixedVec_anti _ hPK
  have hbP (t : T) (ht : t ∈ (fixedVec τ.rep P)ᗮ) (s : T) : b (s + t) = b s :=
    hbadd s t (Submodule.orthogonal_le inf_le_left ht)
  have hbK (s u : T) (hu : u ∈ fixedVec τ.rep K) : b (s + u) = b s :=
    hbadd s u (Submodule.orthogonal_le inf_le_right (Submodule.le_orthogonal_orthogonal _ hu))
  refine ⟨b + c, ⟨fun l t => ?_, fun t => ?_, fun t u hu => ?_, fun t ht => ?_⟩, fun t => ?_⟩
  · change b _ + c _ = ρ l (b t + c t)
    rw [hb, hc.equivariant, map_add]
    rfl
  · exact add_mem (hbU t).2 (Submodule.orthogonal_le hV (hc.mem t))
  · change b _ + c _ = b t + c t
    rw [hbK t u hu, hc.add t u (hT hu)]
  · have h₁ : b t = -c t := eq_neg_of_add_eq_zero_left ht
    have h₂ : b t = 0 := Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (fixedVec η P)) _
      (hbU t).1 (h₁ ▸ Submodule.neg_mem _ (hc.mem t))
    have h₃ : t ∈ fixedVec τ.rep P := hc.mem_of_eq_zero t (by rwa [h₂, zero_eq_neg] at h₁)
    have h₄ : t - (fixedVec τ.rep K).starProjection t ∈ W :=
      ⟨sub_mem h₃ (hT (Submodule.starProjection_apply_mem _ t)),
        (fixedVec τ.rep K).sub_starProjection_mem_orthogonal t⟩
    have h₅ : t - (fixedVec τ.rep K).starProjection t = 0 := by
      have h₆ : t - (fixedVec τ.rep K).starProjection t ∈ Wᗮ :=
        sub_mem (hb0 t h₂) (Submodule.orthogonal_le inf_le_right
          (Submodule.le_orthogonal_orthogonal _ (Submodule.starProjection_apply_mem _ t)))
      exact Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint W) _ h₄ h₆
    rw [sub_eq_zero.mp h₅]
    exact Submodule.starProjection_apply_mem _ t
  · change b t + c t = b _ + c _ + c t
    rw [hc.apply_eq_zero (Submodule.starProjection_apply_mem _ t), add_zero]
    congr 1
    have h₁ := hbP _ ((fixedVec τ.rep P).sub_starProjection_mem_orthogonal t)
      ((fixedVec τ.rep P).starProjection t)
    rwa [add_sub_cancel] at h₁

/-- **Maps of the normal directions for a chain.** Let `P 0 ⊆ P 1 ⊆ …` be normal subgroups of the
finite group `L`, and let `dim T^J - dim T^{J K} ≤ dim V^J - dim V^{J K}` for each `K = P i` and for
the isotropy groups `J` of vectors of `T` which do not contain `K`. There are maps `c i` of the
normal directions for `P i` such that `c (i + 1)` is the sum of its restriction to the vectors fixed
by `P i` and of `c i`. -/
theorem LinearTube.exists_isNormalMap_seq [Finite L] (P : ℕ → Subgroup L) (hn : ∀ i, (P i).Normal)
    (hP : Monotone P) (h : ∀ i (t : T) (J : Subgroup L), (∀ l, l ∈ J ↔ τ.rep l t = t) → ¬ P i ≤ J →
      finrank ℝ (fixedVec τ.rep J) + finrank ℝ (fixedVec (ρ.comp L.subtype) (J ⊔ P i)) ≤
        finrank ℝ (fixedVec (ρ.comp L.subtype) J) + finrank ℝ (fixedVec τ.rep (J ⊔ P i))) :
    ∃ c : ℕ → C(T, V), (∀ i, τ.IsNormalMap ρ (P i) (c i)) ∧
      ∀ i t, c (i + 1) t = c (i + 1) ((fixedVec τ.rep (P i)).starProjection t) + c i t := by
  have h₀ : ∃ c : C(T, V), τ.IsNormalMap ρ (P 0) c := by
    obtain ⟨c, hc, -⟩ := LinearTube.exists_isNormalMap_add (P := ⊥) (K := P 0) bot_le
      (fun t J hJ _ hKJ => h 0 t J hJ hKJ) (τ.isNormalMap_bot ρ)
    exact ⟨c, hc⟩
  have hs (i : ℕ) (c : {c : C(T, V) // τ.IsNormalMap ρ (P i) c}) :=
    LinearTube.exists_isNormalMap_add (hP i.le_succ) (fun t J hJ _ hKJ => h (i + 1) t J hJ hKJ) c.2
  choose f hf hf' using hs
  let c : ∀ i, {c : C(T, V) // τ.IsNormalMap ρ (P i) c} :=
    fun i => Nat.rec ⟨h₀.choose, h₀.choose_spec⟩ (fun i c => ⟨f i c, hf i c⟩) i
  exact ⟨fun i => (c i).1, fun i => (c i).2, fun i t => hf' i (c i) t⟩

/-- **The normal model** of a map of the normal directions for `K ⊆ L`, in the chart for `L`
restricted to `K`. -/
def LinearTube.IsNormalMap.model {K : Subgroup G} (hKL : K ≤ L) {c : C(T, V)}
    (hc : τ.IsNormalMap ρ (K.subgroupOf L) c)
    (h : finrank ℝ (τ.restrict hKL).fix + 1 = finrank ℝ (fixedVec ρ K)) :
    NormalModel (τ.restrict hKL) ρ where
  A := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod, finrank_self]; exact h)
  c := c
  c_smul k t := hc.equivariant (Subgroup.inclusion hKL k) t
  c_mem t := by
    have hle : fixedVec ρ K ≤ fixedVec (ρ.comp L.subtype) (K.subgroupOf L) :=
      fun _ hv l hl => hv l hl
    exact Submodule.orthogonal_le hle (hc.mem t)
  c_add t u hu := hc.add t u fun l hl => hu ⟨l, hl⟩ (Subgroup.mem_top _)
  mem_of_c_eq_zero t ht k _ := hc.mem_of_eq_zero t ht (Subgroup.inclusion hKL k) k.2

end TopComb.OrbitDegree
