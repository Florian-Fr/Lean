module

public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.BurnsideRingLie.GhostBasis
public import TopComb.EquivariantHomotopy.DegreeCongruences.DegreeCharacters
public import TopComb.EquivariantHomotopy.SphereDegreesLie.Realization

/-!
# Congruences between the degrees of maps between representation spheres, compact Lie groups

Let `V` and `W` be unitary representations of a compact Lie group `G` with `dim V^H = dim W^H` for
all closed subgroups `H`, and let `φ(G)` be the space of the conjugacy classes `(H)` of closed
subgroups with finite `WH = NH/H`. A `G`-map `f : S(V) → S(W)` has a degree function
`φ(G) → ℤ`, `(H) ↦ d(f^H)`.

* `TopComb.UnitaryRep.degreeFunction`, `isLocallyConstant_degreeFunction`: the degree function and
  its continuity.
* `TopComb.UnitaryRep.SatisfiesLieCongruence`: the congruence
  `∑_(K) n(H, K) z(K) ≡ 0 mod |WH|`, the sum over `(K) ∈ φ(G)`, for a function `z` on `φ(G)`;
  `satisfiesLieCongruence_degreeFunction`: it holds for degree functions.
* `TopComb.UnitaryRep.satisfiesLieCongruence_iff_int`: the form with integral
  coefficients.
* `TopComb.UnitaryRep.exists_degreeFunction_eq_iff`: **the characterization of the degree
  functions** by the congruences and the conditions `z(H) = 1` if `V^H = 0` and `z(H) = z(K)` if
  `V^H = V^K`.
* `TopComb.UnitaryRep.exists_fixedDegree_eq_of_family_of_lie`: the inductive step.
* `TopComb.UnitaryRep.exists_fixedDegree_eq_iff_of_lie_of_finite`: the theorem for finite groups as
  a special case.

See T. tom Dieck, *Transformation Groups*, II (5.14) and (5.17), pp. 136–138. For finite groups see
`TopComb.UnitaryRep.SatisfiesCongruence` and
`TopComb.UnitaryRep.exists_fixedDegree_eq_of_congruences`. The congruences follow from those for the
finite groups `WH`; no equivariant `K`-theory for infinite groups is used.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction Topology Filter

namespace TopComb.UnitaryRep

open BurnsideRing HomotopyRep

/-! ### Fixed spaces -/

section FixedSpaces

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- `V^K ⊆ V^H` if `H ⊆ K`. -/
theorem fixed_le_fixed {H K : Subgroup G} (h : H ≤ K) : fixed ρ K ≤ fixed ρ H :=
  fun _ hv g hg ↦ hv g (h hg)

/-- The vectors fixed by `H` are fixed by the closure of `H`. -/
theorem fixed_topologicalClosure [TopologicalSpace G] [IsTopologicalGroup G]
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (H : Subgroup G) :
    fixed ρ H.topologicalClosure = fixed ρ H := by
  refine le_antisymm (fixed_le_fixed H.le_topologicalClosure) fun v hv g hg ↦ ?_
  have h1 : IsClosed {g : G | ρ g v = v} :=
    isClosed_eq (hρ.comp (continuous_id.prodMk continuous_const)) continuous_const
  exact closure_minimal (fun g hg ↦ hv g hg) h1 hg

/-- If `dim V^H = dim W^H` for the closed subgroups, then for all subgroups. -/
theorem finrank_fixed_eq_of_isClosed [TopologicalSpace G] [IsTopologicalGroup G]
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K))
    (H : Subgroup G) : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
  rw [← fixed_topologicalClosure hρ, ← fixed_topologicalClosure hσ]
  exact h _ H.isClosed_topologicalClosure

/-- The subspace `V^H` is determined by the fixed point set `S(V)^H`. -/
theorem fixed_eq_of_fixedPoints_eq {H K : Subgroup G}
    (h : fixedPoints H (Sphere ρ) = fixedPoints K (Sphere ρ)) : fixed ρ H = fixed ρ K := by
  have key {H K : Subgroup G} (h : fixedPoints H (Sphere ρ) = fixedPoints K (Sphere ρ)) :
      fixed ρ H ≤ fixed ρ K := by
    intro v hv
    by_cases h0 : v = 0
    · exact h0 ▸ zero_mem _
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hc : ((‖v‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hv0)
    let x : Sphere ρ := ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hv0]⟩
    have hx : x ∈ fixedPoints K (Sphere ρ) :=
      h.le fun g ↦ Sphere.ext (((fixed ρ H).smul_mem _ hv) g g.2)
    exact ((fixed ρ K).smul_mem_iff hc).1 fun g hg ↦ congrArg Subtype.val (hx ⟨g, hg⟩)
  exact le_antisymm (key h) (key h.symm)

/-- `(V ⊕ W)^H = V^H ⊕ W^H`, for vectors. -/
theorem mem_fixed_sumRep {H : Subgroup G} {v : V} {w : W} :
    WithLp.toLp 2 (v, w) ∈ fixed (sumRep ρ σ) H ↔ v ∈ fixed ρ H ∧ w ∈ fixed σ H := by
  refine ⟨fun h ↦ ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩, fun h g hg ↦ ?_⟩
  · exact congrArg (fun x : WithLp 2 (V × W) ↦ x.fst) (h g hg)
  · exact congrArg (fun x : WithLp 2 (V × W) ↦ x.snd) (h g hg)
  · exact congrArg (WithLp.toLp 2) (Prod.ext (h.1 g hg) (h.2 g hg))

/-- `(V ⊕ W)^H = (V ⊕ W)^K` implies `V^H = V^K` and `W^H = W^K`. -/
theorem fixed_eq_of_fixed_sumRep_eq {H K : Subgroup G}
    (h : fixed (sumRep ρ σ) H = fixed (sumRep ρ σ) K) :
    fixed ρ H = fixed ρ K ∧ fixed σ H = fixed σ K := by
  refine ⟨Submodule.ext fun v ↦ ?_, Submodule.ext fun w ↦ ?_⟩
  · have h1 (L : Subgroup G) := mem_fixed_sumRep (ρ := ρ) (σ := σ) (H := L) (v := v) (w := 0)
    simp only [zero_mem, and_true] at h1
    rw [← h1, ← h1, h]
  · have h1 (L : Subgroup G) := mem_fixed_sumRep (ρ := ρ) (σ := σ) (H := L) (v := 0) (w := w)
    simp only [zero_mem, true_and] at h1
    rw [← h1, ← h1, h]

/-- The direct sum of two continuous representations is continuous. -/
theorem continuous_sumRep [TopologicalSpace G] (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2)
    (hσ : Continuous fun p : G × W ↦ σ p.1 p.2) :
    Continuous fun p : G × WithLp 2 (V × W) ↦ sumRep ρ σ p.1 p.2 := by
  have h1 : Continuous fun p : G × WithLp 2 (V × W) ↦ WithLp.ofLp p.2 :=
    (WithLp.prod_continuous_ofLp 2 V W).comp continuous_snd
  exact (WithLp.prod_continuous_toLp 2 V W).comp
    ((hρ.comp (continuous_fst.prodMk (continuous_fst.comp h1))).prodMk
      (hσ.comp (continuous_fst.prodMk (continuous_snd.comp h1))))

end FixedSpaces

/-! ### Congruences at one subgroup -/

section General

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The congruence at `H` determines `z(H)` modulo `|WH|` by the values `z(K)` for the groups `K`
with `H < K ≤ NH`. In `TopComb.UnitaryRep.SatisfiesCongruence.modEq` the values at all `K > H` are
used. -/
theorem SatisfiesCongruence.modEq_of_weylPreimage {z z' : Subgroup G → ℤ} {H : Subgroup G}
    [Finite H.WeylGroup] (h : SatisfiesCongruence ρ σ z H) (h' : SatisfiesCongruence ρ σ z' H)
    (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    (hz' : ∀ (g : G) H, z' (H.map (MulAut.conj g).toMonoidHom) = z' H)
    (hd : ∀ L : Subgroup H.WeylGroup, L ≠ ⊥ → z (weylPreimage H L) = z' (weylPreimage H L)) :
    z H ≡ z' H [ZMOD Nat.card H.WeylGroup] := by
  classical
  have := finite_subgroup (G := H.WeylGroup)
  let _ := Fintype.ofFinite (Subgroup H.WeylGroup)
  obtain ⟨m, hm⟩ := (satisfiesCongruence_iff hz H).1 h
  obtain ⟨m', hm'⟩ := (satisfiesCongruence_iff hz' H).1 h'
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥), degreeNumber_bot,
    weylPreimage_bot, one_mul] at hm hm'
  rw [Finset.sum_congr rfl fun L hL ↦ by rw [hd L (Finset.ne_of_mem_erase hL)]] at hm
  refine (Int.modEq_iff_dvd.2 ⟨m - m', ?_⟩).symm
  have h2 : ((z H - z' H : ℤ) : ℂ) = ((Nat.card H.WeylGroup * (m - m') : ℤ) : ℂ) := by
    push_cast
    linear_combination hm - hm'
  exact Int.cast_injective h2

end General

/-! ### Functions on `φ(G)` -/

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open scoped Classical in
/-- A function on `φ(G)` as a function on all subgroups: the value at the closed subgroups `H` with
finite `WH` is `z(H)`, and it is zero at the other subgroups. -/
def extendClassFunction (z : finiteWeylClasses G → ℤ) (H : Subgroup G) : ℤ :=
  if h : IsClosed (H : Set G) ∧ Finite (NormalizerQuotient H) then z ⟨.mk (.mk H h.1), h.2⟩ else 0

/-- The value at a closed subgroup `H` with finite `WH` is `z(H)`. -/
theorem extendClassFunction_toSubgroup (z : finiteWeylClasses G → ℤ) (H : SubgroupSpace G)
    (hH : Finite (NormalizerQuotient H.toSubgroup)) :
    extendClassFunction z H.toSubgroup = z ⟨.mk H, hH⟩ :=
  dite_eq_left (c := IsClosed (H.toSubgroup : Set G) ∧ Finite (NormalizerQuotient H.toSubgroup))
    ⟨H.isClosed, hH⟩

/-- The value at all other subgroups is zero. -/
theorem extendClassFunction_of_not (z : finiteWeylClasses G → ℤ) {H : Subgroup G}
    (h : ¬ (IsClosed (H : Set G) ∧ Finite (NormalizerQuotient H))) :
    extendClassFunction z H = 0 := dite_eq_right h

/-- The function on the subgroups is invariant under conjugation. -/
theorem extendClassFunction_conj (z : finiteWeylClasses G → ℤ) (g : G) (H : Subgroup G) :
    extendClassFunction z (H.map (MulAut.conj g).toMonoidHom) = extendClassFunction z H := by
  have key (H : Subgroup G) (g : G) (hH : IsClosed (H : Set G) ∧ Finite (NormalizerQuotient H)) :
      IsClosed ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ∧
        Finite (NormalizerQuotient (H.map (MulAut.conj g).toMonoidHom)) := by
    refine ⟨(g • SubgroupSpace.mk H hH.1).isClosed, ?_⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_normalizerQuotient (orbitType_mk_eq_mk_iff.2 ⟨g, rfl⟩ :
      OrbitType.mk H = OrbitType.mk (H.map (MulAut.conj g).toMonoidHom))
    have := hH.2
    exact Finite.of_equiv _ e.toEquiv
  by_cases hH : IsClosed (H : Set G) ∧ Finite (NormalizerQuotient H)
  · obtain ⟨K, rfl⟩ : ∃ K : SubgroupSpace G, K.toSubgroup = H := ⟨.mk H hH.1, rfl⟩
    have h1 : K.toSubgroup.map (MulAut.conj g).toMonoidHom = (g • K).toSubgroup := rfl
    have h2 := (key K.toSubgroup g hH).2
    rw [h1] at h2 ⊢
    rw [extendClassFunction_toSubgroup z K hH.2, extendClassFunction_toSubgroup z (g • K) h2]
    exact congrArg z (Subtype.ext (SubgroupClassSpace.mk_smul g _))
  · rw [extendClassFunction_of_not z hH, extendClassFunction_of_not z fun h ↦ hH ?_]
    have h1 := key _ g⁻¹ h
    rwa [Subgroup.map_map, show (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      MonoidHom.id G from MonoidHom.ext fun x ↦ by
        change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
        group, Subgroup.map_id] at h1

/-- The function on `φ(G)` given by a conjugation invariant function `z` on the subgroups has the
value `z(H)` at `(H)`. -/
theorem extendClassFunction_rep {z : Subgroup G → ℤ}
    (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H) (H : SubgroupSpace G)
    (hH : Finite (NormalizerQuotient H.toSubgroup)) :
    extendClassFunction (fun c ↦ z c.1.rep.toSubgroup) H.toSubgroup = z H.toSubgroup := by
  rw [extendClassFunction_toSubgroup _ H hH]
  exact eq_of_orbitType_eq hz (congrArg SubgroupClassSpace.toOrbitType
    (SubgroupClassSpace.mk H).mk_rep)

/-- A sum over the orbit types with a function on `φ(G)`, extended by zero, is a sum over
`φ(G)`. -/
theorem finsum_extendClassFunction (z : finiteWeylClasses G → ℤ) {a : Subgroup G → ℂ}
    (ha : ∀ H K : Subgroup G, OrbitType.mk H = OrbitType.mk K → a H = a K) :
    ∑ᶠ o : OrbitType G, a o.out * extendClassFunction z o.out =
      ∑ᶠ c : finiteWeylClasses G, a c.1.rep.toSubgroup * z c := by
  let e : finiteWeylClasses G → OrbitType G := fun c ↦ c.1.toOrbitType
  have he : Function.Injective e := fun c d h ↦
    Subtype.ext (SubgroupClassSpace.toOrbitType_injective h)
  have hrep (c : finiteWeylClasses G) : OrbitType.mk c.1.rep.toSubgroup = e c := by
    change (SubgroupClassSpace.mk c.1.rep).toOrbitType = _
    rw [c.1.mk_rep]
  have hval (c : finiteWeylClasses G) :
      a (e c).out * extendClassFunction z (e c).out = a c.1.rep.toSubgroup * z c := by
    have h1 : OrbitType.mk (e c).out = OrbitType.mk c.1.rep.toSubgroup := by
      rw [hrep, OrbitType.mk_out]
    have hc : Finite (NormalizerQuotient c.1.rep.toSubgroup) :=
      mk_mem_finiteWeylClasses_iff.1 (c.1.mk_rep.symm ▸ c.2)
    rw [ha _ _ h1, eq_of_orbitType_eq (extendClassFunction_conj z) h1,
      extendClassFunction_toSubgroup z _ hc]
    exact congrArg (fun d ↦ a c.1.rep.toSubgroup * (z d : ℂ)) (Subtype.ext c.1.mk_rep)
  let F : OrbitType G → ℂ := fun o ↦ a o.out * extendClassFunction z o.out
  rw [← finsum_congr hval]
  refine Eq.trans ?_ (finsum_mem_range (f := F) he)
  rw [finsum_mem_def]
  refine finsum_congr fun o ↦ ?_
  by_cases ho : o ∈ range e
  · rw [indicator_of_mem ho]
  · rw [indicator_of_notMem ho]
    refine (congrArg (fun n : ℤ ↦ a o.out * (n : ℂ))
      (extendClassFunction_of_not z fun h ↦ ho ?_)).trans (by rw [Int.cast_zero, mul_zero])
    refine ⟨⟨.mk (.mk o.out h.1), h.2⟩, ?_⟩
    exact (congrArg OrbitType.mk rfl).trans o.mk_out

end Lie

/-! ### The congruences on `φ(G)` -/

section Congruence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- **The congruence II (5.14)** at `H` for a function `z` on `φ(G)`: the sum
`∑_(K) n(H, K) z(K)` over `(K) ∈ φ(G)` is an integral multiple of `|WH|`. -/
def SatisfiesLieCongruence (z : finiteWeylClasses G → ℤ) (H : Subgroup G)
    [Finite H.WeylGroup] : Prop :=
  ∃ m : ℤ, ∑ᶠ c : finiteWeylClasses G, weylCoefficient ρ σ H c.1.rep.toSubgroup * z c =
    Nat.card H.WeylGroup * m

variable {ρ σ}

/-- The congruence for a function on `φ(G)` is the congruence for its extension by zero. -/
theorem satisfiesLieCongruence_iff (z : finiteWeylClasses G → ℤ) (H : Subgroup G)
    [Finite H.WeylGroup] :
    SatisfiesLieCongruence ρ σ z H ↔ SatisfiesCongruence ρ σ (extendClassFunction z) H := by
  rw [SatisfiesLieCongruence, SatisfiesCongruence,
    finsum_extendClassFunction z fun _ _ h ↦ weylCoefficient_congr ρ σ h]

/-- For a function `z` on all subgroups the congruence at a closed subgroup `H` of a compact Lie
group depends only on the values of `z` at the closed subgroups with finite Weyl group. -/
theorem satisfiesCongruence_iff_of_eq [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {z z' : Subgroup G → ℤ}
    (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    (hz' : ∀ (g : G) H, z' (H.map (MulAut.conj g).toMonoidHom) = z' H)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) → z K = z' K)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) [hW : Finite H.WeylGroup] :
    SatisfiesCongruence ρ σ z H ↔ SatisfiesCongruence ρ σ z' H := by
  have : Finite (NormalizerQuotient (SubgroupSpace.mk H hH).toSubgroup) := hW
  rw [satisfiesCongruence_iff hz, satisfiesCongruence_iff hz', finsum_congr fun L ↦ ?_]
  have h1 : IsClosed (weylPreimage H L : Set G) :=
    SubgroupSpace.isClosed_weylPreimage (.mk H hH) L
  rw [h _ h1 (finite_normalizerQuotient_of_map_conj_le hG hH h1 hW (g := 1) (by
    rw [map_one, show (1 : MulAut G).toMonoidHom = MonoidHom.id G from rfl, Subgroup.map_id]
    exact le_weylPreimage H L))]

/-- `n(H, H) = 1` for a closed subgroup `H` of a compact group with finite `WH`. -/
theorem weylCoefficient_self_of_isClosed [CompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite H.WeylGroup] : weylCoefficient ρ σ H H = 1 := by
  rw [weylCoefficient, finsum_eq_single _ ⟨⊥, by rw [weylPreimage_bot]⟩, degreeNumber_bot]
  rintro ⟨L, hL⟩ hne
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hL
  exact (weylPreimage_ne H (fun h ↦ hne (Subtype.ext h))
    (eq_of_le_of_map_conj_eq hH (le_weylPreimage H L) hg)).elim

/-- If the coefficients `n(H, K)` are integers, for example if `dim V^K = dim W^K` for all `K` (see
`TopComb.UnitaryRep.exists_int_weylCoefficient`), the congruence is
`∑_(K) n(H, K) z(K) ≡ 0 mod |WH|`, the sum over `(K) ∈ φ(G)`. -/
theorem satisfiesLieCongruence_iff_int (H : Subgroup G)
    [Finite H.WeylGroup] {n : finiteWeylClasses G → ℤ}
    (hn : ∀ c, (n c : ℂ) = weylCoefficient ρ σ H c.1.rep.toSubgroup) (z : finiteWeylClasses G → ℤ) :
    SatisfiesLieCongruence ρ σ z H ↔
      ∑ᶠ c : finiteWeylClasses G, n c * z c ≡ 0 [ZMOD Nat.card H.WeylGroup] := by
  have := finite_subgroup (G := H.WeylGroup)
  have hfin : (Function.support fun c : finiteWeylClasses G ↦ n c * z c).Finite := by
    let e : finiteWeylClasses G → OrbitType G := fun c ↦ c.1.toOrbitType
    have he : Function.Injective e := fun c d h ↦
      Subtype.ext (SubgroupClassSpace.toOrbitType_injective h)
    refine Finite.of_finite_image (f := e) ((finite_range fun L : Subgroup H.WeylGroup ↦
      OrbitType.mk (weylPreimage H L)).subset ?_) he.injOn
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨L, -, hL⟩ := exists_of_weylCoefficient_ne_zero ρ σ (H := H)
      (K := c.1.rep.toSubgroup) (by
        rw [← hn]
        exact Int.cast_ne_zero.2 (left_ne_zero_of_mul hc))
    exact ⟨L, hL.trans (congrArg SubgroupClassSpace.toOrbitType c.1.mk_rep)⟩
  have h1 : ∑ᶠ c : finiteWeylClasses G, weylCoefficient ρ σ H c.1.rep.toSubgroup * z c =
      ((∑ᶠ c : finiteWeylClasses G, n c * z c : ℤ) : ℂ) := by
    refine Eq.trans ?_ (AddMonoidHom.map_finsum (Int.castAddHom ℂ) hfin).symm
    refine finsum_congr fun c ↦ ?_
    rw [← hn, ← Int.cast_mul]
    rfl
  rw [SatisfiesLieCongruence, h1, Int.modEq_zero_iff_dvd, dvd_def]
  exact exists_congr fun m ↦ by exact_mod_cast Iff.rfl

/-- For a conjugation invariant function `z` on all subgroups of a compact Lie group the congruence
at a closed subgroup `H` with finite `WH` is the congruence for the restriction of `z` to `φ(G)`. -/
theorem satisfiesLieCongruence_rep_iff [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {z : Subgroup G → ℤ}
    (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite H.WeylGroup] :
    SatisfiesLieCongruence ρ σ (fun c ↦ z c.1.rep.toSubgroup) H ↔ SatisfiesCongruence ρ σ z H := by
  rw [satisfiesLieCongruence_iff]
  exact satisfiesCongruence_iff_of_eq hG (extendClassFunction_conj _) hz
    (fun K hK hKW ↦ extendClassFunction_rep hz (.mk K hK) hKW) hH

end Congruence

/-! ### Continuity -/

section Continuity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **Fixed spaces near a class of `ψ(G)`**: every class near `(H)` is the class of a closed
subgroup `K ⊆ H` with `V^K = V^H`. -/
theorem eventually_exists_fixed_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (H : SubgroupSpace G) :
    ∀ᶠ c in 𝓝 (SubgroupClassSpace.mk H), ∃ K : SubgroupSpace G, K ≤ H ∧
      SubgroupClassSpace.mk K = c ∧ fixed ρ K.toSubgroup = fixed ρ H.toSubgroup := by
  have h := isGENR_sphere hρ
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  have hH : IsGENR H.toSubgroup (Sphere ρ) :=
    h.of_monoidHom H.toSubgroup.subtype continuous_subtype_val fun _ _ => rfl
  filter_upwards [SubgroupClassSpace.eventually_exists_fixedPoints_eq (X := Sphere ρ)
    (H.subconjugateNear hG)
    (hH.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ H.isClosed))]
  rintro _ ⟨K, hKH, rfl, hK⟩
  exact ⟨K, hKH, rfl, fixed_eq_of_fixedPoints_eq hK⟩

/-- **Condition (iii) of II (5.17) implies continuity**: a function `z` on `φ(G)` with
`z(H) = z(K)` if `V^H = V^K`, for a representation `V`, is locally constant. -/
theorem isLocallyConstant_of_fixed_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {z : finiteWeylClasses G → ℤ}
    (hfix : ∀ (H K : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup))
      (hK : Finite (NormalizerQuotient K.toSubgroup)),
      fixed ρ H.toSubgroup = fixed ρ K.toSubgroup → z ⟨.mk H, hH⟩ = z ⟨.mk K, hK⟩) :
    IsLocallyConstant z := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨c, hc⟩
  induction c using SubgroupClassSpace.ind with | h H => ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_exists_fixed_eq hG hρ H)]
  rintro ⟨_, hd⟩ ⟨K, -, rfl, hK⟩
  exact hfix K H hd hc hK

/-- **The degree function** `φ(G) → ℤ`, `(H) ↦ d(f^H)`, of a `G`-map `f : S(V) → S(W)`. -/
def degreeFunction (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (c : finiteWeylClasses G) : ℤ :=
  fixedDegree f c.1.rep.toSubgroup

omit [CompactSpace G] in
/-- The value of the degree function at the class of `H` is `d(f^H)`. -/
theorem degreeFunction_mk (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : SubgroupSpace G)
    (hH : Finite (NormalizerQuotient H.toSubgroup)) :
    degreeFunction f ⟨.mk H, hH⟩ = fixedDegree f H.toSubgroup := by
  refine eq_of_orbitType_eq (fixedDegree_conj f) ?_
  exact congrArg SubgroupClassSpace.toOrbitType (SubgroupClassSpace.mk H).mk_rep

/-- **Degree functions are continuous**: the function `(H) ↦ d(f^H)` on `φ(G)` is locally
constant. -/
theorem isLocallyConstant_degreeFunction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) : IsLocallyConstant (degreeFunction f) := by
  refine isLocallyConstant_of_fixed_eq (ρ := sumRep ρ σ) hG (continuous_sumRep hρ hσ)
    fun H K hH hK h ↦ ?_
  rw [degreeFunction_mk, degreeFunction_mk]
  exact fixedDegree_eq_of_fixed_eq f (fixed_eq_of_fixed_sumRep_eq h).1
    (fixed_eq_of_fixed_sumRep_eq h).2

end Continuity

/-! ### The characterization of the degree functions -/

section Realization

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **The congruences II (5.14) for degree functions**: for a `G`-map `f : S(V) → S(W)` and a closed
subgroup `H` with finite `WH`, `∑_(K) n(H, K) d(f^K) ≡ 0 mod |WH|`, the sum over `(K) ∈ φ(G)`. -/
theorem satisfiesLieCongruence_degreeFunction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : SubgroupSpace G)
    [hW : Finite H.toSubgroup.WeylGroup] :
    SatisfiesLieCongruence ρ σ (degreeFunction f) H.toSubgroup := by
  exact (satisfiesLieCongruence_rep_iff (H := H.toSubgroup) hG (fixedDegree_conj f) H.isClosed).2
    (satisfiesCongruence_fixedDegree f H.toSubgroup)

/-- **Characterization of the degree functions for compact Lie groups** (tom Dieck, *Transformation
Groups*, Theorem II (5.17)). Let `V` and `W` be unitary representations of the compact Lie group `G`
with `dim V^H = dim W^H` for all closed subgroups `H`. A function `z` on `φ(G)` is the degree
function of a `G`-map `S(V) → S(W)` if and only if the congruences
`∑_(K) n(H, K) z(K) ≡ 0 mod |WH|` hold for all `(H) ∈ φ(G)`, `z(H) = 1` if `V^H = 0`, and
`z(H) = z(K)` if `V^H = V^K`. -/
theorem exists_degreeFunction_eq_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K))
    (z : finiteWeylClasses G → ℤ) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), degreeFunction f = z) ↔
      (∀ (H : SubgroupSpace G) (_ : Finite H.toSubgroup.WeylGroup),
        SatisfiesLieCongruence ρ σ z H.toSubgroup) ∧
      (∀ (H : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup)),
        finrank ℂ (fixed ρ H.toSubgroup) = 0 → z ⟨.mk H, hH⟩ = 1) ∧
      ∀ (H K : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup))
        (hK : Finite (NormalizerQuotient K.toSubgroup)),
        fixed ρ H.toSubgroup = fixed ρ K.toSubgroup → z ⟨.mk H, hH⟩ = z ⟨.mk K, hK⟩ := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun H _ ↦ satisfiesLieCongruence_degreeFunction hG f H, fun H hH h0 ↦ ?_,
      fun H K hH hK hHK ↦ ?_⟩
    · rw [degreeFunction_mk]
      exact fixedDegree_eq_one f h0 ((h _ H.isClosed).symm.trans h0)
    · rw [degreeFunction_mk, degreeFunction_mk]
      exact fixedDegree_eq_of_fixed_eq_left (finrank_fixed_eq_of_isClosed hρ hσ h) f hHK
  · rintro ⟨h1, h2, h3⟩
    have hv (H : Subgroup G) (hH : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) :
        extendClassFunction z H = z ⟨.mk (.mk H hH), hW⟩ :=
      extendClassFunction_toSubgroup z (.mk H hH) hW
    have hstep : ∀ H ∈ isotropyTypes G (Sphere ρ), Finite (NormalizerQuotient H) →
        ∀ f : EquivariantMap G (Sphere ρ) (Sphere σ),
          (∀ L : Subgroup G, IsClosed (L : Set G) → H < L →
            fixedDegree f L = extendClassFunction z L) →
          extendClassFunction z H ≡ fixedDegree f H [ZMOD Nat.card (NormalizerQuotient H)] := by
      intro H hHi hW f hf
      have hH : IsClosed (H : Set G) := by
        have := continuousSMul_sphere hρ
        have := (isGENR_sphere hρ).isENR.metrizableSpace
        obtain ⟨x, rfl⟩ := hHi
        exact isClosed_stabilizer_of_continuousSMul x
      have hW' : Finite (NormalizerQuotient (SubgroupSpace.mk H hH).toSubgroup) := hW
      refine ((satisfiesLieCongruence_iff z H).1 (h1 (.mk H hH) hW)).modEq_of_weylPreimage
        (satisfiesCongruence_fixedDegree f H) (extendClassFunction_conj z) (fixedDegree_conj f)
        fun L hL ↦ (hf _ (SubgroupSpace.isClosed_weylPreimage (.mk H hH) L) ?_).symm
      exact lt_of_le_of_ne (le_weylPreimage H L) (weylPreimage_ne H hL).symm
    obtain ⟨f, hf⟩ := exists_fixedDegree_eq_of_steps hG hρ hσ h (z := extendClassFunction z)
      (fun g H _ _ ↦ extendClassFunction_conj z g H)
      (fun H hH hW h0 ↦ (hv H hH hW).trans (h2 (.mk H hH) hW h0))
      (fun H L hH hW hL hLW hHL ↦ (hv H hH hW).trans
        ((h3 (.mk H hH) (.mk L hL) hW hLW hHL).trans (hv L hL hLW).symm)) hstep
    refine ⟨f, funext fun ⟨c, hc⟩ ↦ ?_⟩
    induction c using SubgroupClassSpace.ind with | h H => ?_
    exact (degreeFunction_mk f H hc).trans ((hf _ H.isClosed hc).trans (hv _ H.isClosed hc))

/-- **The inductive step** (tom Dieck, II (5.18)). Let `f : S(V) → S(W)` be a `G`-map with
`d(f^L) = z(L)` for the closed groups `L` in a family `T` of subgroups which is closed under
conjugation and under larger groups. Let `H ∉ T` be an isotropy group of `S(V)` with finite `WH`
such that all larger closed groups are in `T`, and let `z` satisfy the congruence at `H`. Then there
is a `G`-map `k` which agrees with `f` on the spaces `S(V)^L`, `L ∈ T`, with `d(k^L) = z(L)` for the
closed groups `L ∈ T` and for the groups `L` conjugate to `H`. -/
theorem exists_fixedDegree_eq_of_family_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K))
    {z : Subgroup G → ℤ} (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    {T : Set (Subgroup G)} (hTc : ∀ L ∈ T, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ T)
    (hTm : ∀ L ∈ T, ∀ L', L ≤ L' → L' ∈ T) {f : EquivariantMap G (Sphere ρ) (Sphere σ)}
    (hf : ∀ L ∈ T, IsClosed (L : Set G) → fixedDegree f L = z L) {H : Subgroup G}
    (hH : H ∈ isotropyTypes G (Sphere ρ)) [hW : Finite H.WeylGroup] (hHT : H ∉ T)
    (hH' : ∀ L : Subgroup G, IsClosed (L : Set G) → H < L → L ∈ T)
    (hc : SatisfiesCongruence ρ σ z H) :
    ∃ k : EquivariantMap G (Sphere ρ) (Sphere σ),
      (∀ L ∈ T, ∀ x ∈ fixedPoints L (Sphere ρ), k x = f x) ∧
      (∀ L ∈ T, IsClosed (L : Set G) → fixedDegree k L = z L) ∧
      ∀ g : G, fixedDegree k (H.map (MulAut.conj g).toMonoidHom) = z H := by
  have hHc : IsClosed (H : Set G) := by
    have := continuousSMul_sphere hρ
    have := (isGENR_sphere hρ).isENR.metrizableSpace
    obtain ⟨x, rfl⟩ := hH
    exact isClosed_stabilizer_of_continuousSMul x
  have hW' : Finite (NormalizerQuotient (SubgroupSpace.mk H hHc).toSubgroup) := hW
  have hmod : z H ≡ fixedDegree f H [ZMOD Nat.card (NormalizerQuotient H)] :=
    hc.modEq_of_weylPreimage (satisfiesCongruence_fixedDegree f H) hz (fixedDegree_conj f)
      fun L hL ↦ by
        have hLc := SubgroupSpace.isClosed_weylPreimage (.mk H hHc) L
        exact (hf _ (hH' _ hLc
          (lt_of_le_of_ne (le_weylPreimage H L) (weylPreimage_ne H hL).symm)) hLc).symm
  obtain ⟨k, hk, hkf⟩ := exists_fixedDegree_eq_of_modEq hG hρ hσ h hH hW ⟨f.1, f.2⟩ hmod
  have hkT (L) (hL : L ∈ T) (x) (hx : x ∈ fixedPoints L (Sphere ρ)) : k.1 x = f x := by
    refine hkf x fun hxH ↦ hHT ?_
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.1
      ((orbitType_mk_mono fun g hg ↦ hx ⟨g, hg⟩ : OrbitType.mk L ≤ orbitTypeOf G x).trans hxH)
    exact hTm _ (hTc L hL g) _ hg
  refine ⟨ofGMap k, hkT, fun L hL hLc ↦ ?_, fun g ↦ (fixedDegree_conj _ g H).trans hk⟩
  exact (fixedDegree_congr fun x hx ↦ hkT L hL x hx).trans (hf L hL hLc)

/-- **Integral coefficients** for compact Lie groups: if `dim V^K = dim W^K` for the closed
subgroups `K`, the numbers `n(H, K)`, `(H) ∈ φ(G)`, are integers, and `n(H, H) = 1`. -/
theorem exists_int_weylCoefficient_of_lie
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K)) :
    ∃ n : SubgroupSpace G → finiteWeylClasses G → ℤ,
      (∀ (H : SubgroupSpace G) [Finite H.toSubgroup.WeylGroup] (c),
        (n H c : ℂ) = weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup) ∧
      ∀ (H : SubgroupSpace G) (hH : Finite (NormalizerQuotient H.toSubgroup)),
        n H ⟨.mk H, hH⟩ = 1 := by
  classical
  have h1 (H : SubgroupSpace G) [Finite H.toSubgroup.WeylGroup] (c : finiteWeylClasses G) :=
    exists_int_weylCoefficient (finrank_fixed_eq_of_isClosed hρ hσ h) H.toSubgroup
      c.1.rep.toSubgroup
  let n : SubgroupSpace G → finiteWeylClasses G → ℤ := fun H c ↦
    if hH : Finite H.toSubgroup.WeylGroup then (h1 H c).choose else 0
  have hn (H : SubgroupSpace G) [hH : Finite H.toSubgroup.WeylGroup] (c : finiteWeylClasses G) :
      (n H c : ℂ) = weylCoefficient ρ σ H.toSubgroup c.1.rep.toSubgroup := by
    rw [show n H c = (h1 H c).choose from dite_eq_left hH]
    exact (h1 H c).choose_spec.symm
  refine ⟨n, hn, fun H hH ↦ Int.cast_injective (α := ℂ) ?_⟩
  have : Finite H.toSubgroup.WeylGroup := hH
  rw [hn, Int.cast_one]
  exact (weylCoefficient_congr ρ σ (congrArg SubgroupClassSpace.toOrbitType
    (SubgroupClassSpace.mk H).mk_rep)).trans
      (weylCoefficient_self_of_isClosed (H := H.toSubgroup) H.isClosed)

end Realization

/-! ### Finite groups -/

section FiniteGroups

variable {G : Type} [Group G] [Finite G] {V W : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The statement of `TopComb.UnitaryRep.exists_fixedDegree_eq_iff` for a finite group, as a special
case of the theorem for compact Lie groups: for the discrete topology all subgroups are closed and
all groups `WH` are finite. -/
theorem exists_fixedDegree_eq_iff_of_lie_of_finite
    (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) (z : Subgroup G → ℤ) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree f H = z H) ↔
      (∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H) ∧
        (∀ H, SatisfiesCongruence ρ σ z H) ∧ (∀ H, finrank ℂ (fixed ρ H) = 0 → z H = 1) ∧
          ∀ H K, fixed ρ H = fixed ρ K → z H = z K := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_finite
  have hρ : Continuous fun p : G × V ↦ ρ p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun g ↦ (ρ g).continuous
  have hσ : Continuous fun p : G × W ↦ σ p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun g ↦ (σ g).continuous
  have key (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H) (H : SubgroupSpace G)
      (hH : Finite (NormalizerQuotient H.toSubgroup)) :
      z (SubgroupClassSpace.mk H).rep.toSubgroup = z H.toSubgroup :=
    eq_of_orbitType_eq hz (congrArg SubgroupClassSpace.toOrbitType (SubgroupClassSpace.mk H).mk_rep)
  have main := exists_degreeFunction_eq_iff hG hρ hσ (fun K _ ↦ h K)
    fun c ↦ z c.1.rep.toSubgroup
  constructor
  · rintro ⟨f, hf⟩
    obtain rfl : fixedDegree f = z := funext hf
    obtain ⟨h1, h2, h3⟩ := main.1 ⟨f, rfl⟩
    have hz := fixedDegree_conj f
    refine ⟨hz, fun H ↦ ?_, fun H h0 ↦ ?_, fun H K hHK ↦ ?_⟩
    · exact (satisfiesLieCongruence_rep_iff hG hz (isClosed_discrete _)).1
        (h1 (.mk H (isClosed_discrete _)) (inferInstanceAs (Finite H.WeylGroup)))
    · rw [← h2 (.mk H (isClosed_discrete _)) (inferInstanceAs (Finite H.WeylGroup)) h0]
      exact (key hz (.mk H (isClosed_discrete _)) (inferInstanceAs (Finite H.WeylGroup))).symm
    · have h4 := h3 (.mk H (isClosed_discrete _)) (.mk K (isClosed_discrete _))
        (inferInstanceAs (Finite H.WeylGroup)) (inferInstanceAs (Finite K.WeylGroup)) hHK
      exact (key hz (.mk H (isClosed_discrete _)) (inferInstanceAs (Finite H.WeylGroup))).symm.trans
        (h4.trans (key hz (.mk K (isClosed_discrete _)) (inferInstanceAs (Finite K.WeylGroup))))
  · rintro ⟨hz, h1, h2, h3⟩
    obtain ⟨f, hf⟩ := main.2 ⟨fun H hH ↦ (satisfiesLieCongruence_rep_iff hG hz H.isClosed).2
      (h1 H.toSubgroup), fun H hH h0 ↦ (key hz H hH).trans (h2 _ h0), fun H K hH hK hHK ↦
        (key hz H hH).trans ((h3 _ _ hHK).trans (key hz K hK).symm)⟩
    refine ⟨f, fun H ↦ ?_⟩
    let H' : SubgroupSpace G := .mk H (isClosed_discrete _)
    have hH : Finite (NormalizerQuotient H'.toSubgroup) := inferInstanceAs (Finite H.WeylGroup)
    exact (degreeFunction_mk f H' hH).symm.trans ((congrFun hf _).trans (key hz H' hH))

end FiniteGroups

end TopComb.UnitaryRep
