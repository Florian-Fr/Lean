module

public import TauCeti.AlgebraicTopology.HopfInvariant.AdamsOperation
public import TopComb.KTheory.AdamsOperations.EvenSpheres
public import TopComb.KTheory.EquivariantMapDegrees.PointedCharacters
public import TopComb.KTheory.HopfInvariantOne.Diagonal

/-!
# The square in the K-theory of a sphere with one cell attached

Let `T` be the space which is obtained from an even sphere `S^V`, `V` a complex vector space, by
attaching a cell of dimension `2 dim V`. Let `x ∈ K(T)` be a class which restricts to the Bott class
of `S^V`.

* `TopComb.KTheory.pull_sphereBottK_of_map_infty`: a pointed self-map `f` of `S^V` acts on the
  Bott class by the degree of `f`.
* `TopComb.KTheory.TwoCellSpace.sq_eq_pull`: `x² = F^* b_W` for the map `F : T → S^V ∧ S^V = S^W`
  which describes the reduced diagonal of `T`.
* `TopComb.KTheory.finrank_eq_of_sq_eq`: if `x²` is an odd multiple of the pullback of the
  Bott class of `T / S^V`, then `dim V = 1`, `2` or `4`.

## References

* J. F. Adams and M. F. Atiyah, *K-theory and the Hopf invariant*, Quart. J. Math. Oxford 17
  (1966), 31–38.
-/

@[expose] public section

noncomputable section

open Module Topology Set
open scoped OnePoint

namespace TopComb.KTheory

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The degree in K-theory of a pointed self-map** `f` of `S^V` is its homological degree. -/
theorem pull_sphereBottK_of_map_infty (f : C(OnePoint V, OnePoint V)) (hf : f ∞ = ∞) :
    pull f (sphereBottK V) = onePointDegree f • sphereBottK V := by
  let ρ : OneElementGroup →* (V ≃ₗᵢ[ℂ] V) := 1
  have h1 (p : OnePoint V) : OnePoint.map (id : V → V) p = p := congrFun OnePoint.map_id p
  have he : UnitaryRep.IsOnePointEquivariant ρ ρ f := fun _ p ↦
    (congrArg f (h1 p)).trans (h1 (f p)).symm
  have h2 := congrArg (unitKEquiv OneElementGroup (OnePoint (UnitSpace V)))
    (UnitaryRep.pull_onePointCoefficient he hf)
  rw [UnitaryRep.onePointCoefficient_of_trivial (fun _ ↦ rfl) (fun _ ↦ rfl) he hf,
    intCast_smul_eq] at h2
  exact (unitKEquiv_pull (UnitaryRep.onePointEquivariantHom he)
    (UnitaryRep.continuous_onePointEquivariantHom he) _).symm.trans h2

namespace TwoCellSpace

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T]
  [T2Space T] [CompactSpace T] (X : TwoCellSpace V E T)

/-- **The square of a class which restricts to the Bott class.** Let `F : T → S^W`,
`S^W = S^V ∧ S^V`, be a map which describes the reduced diagonal of `T`. Then `x² = F^* b_W` for
every class `x` which restricts to the Bott class of `S^V`. -/
theorem sq_eq_pull (φ : (V × V) ≃ₗ[ℂ] W) (D : X.Diagonal (φ.restrictScalars ℝ))
    {x : K T} (hx : pull X.base x = sphereBottK V) :
    x * x = pull D.toSmash (sphereBottK W) := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ProperSpace W := FiniteDimensional.proper ℂ W
  have hx0 : K.rankAt (X.base ∞) x = 0 := by
    rw [← K.rankAt_pull, hx, rankAt_infty_sphereBottK]
  obtain ⟨S, _, _, _, s₀, m, hm₁, hm₂, hm⟩ := exists_smash_eq_mul (X.base ∞) (X.base ∞)
  obtain ⟨w, hw⟩ := hm x x hx0 hx0
  -- the inclusion of the smash product of the spheres
  let q : C(OnePoint V × OnePoint V, OnePoint W) := sphereAddMap φ
  have hq : IsQuotientMap q := (isCollapse_sphereAdd (φ.restrictScalars ℝ)).isQuotientMap.comp
    (Homeomorph.prodComm _ _).isQuotientMap
  let g : C(OnePoint V × OnePoint V, S) :=
    ⟨fun p ↦ m (X.base p.2, X.base p.1), by fun_prop⟩
  have hg (p : OnePoint V × OnePoint V) (h : p.1 = ∞ ∨ p.2 = ∞) : g p = s₀ := by
    rcases h with h | h
    · change m (X.base p.2, X.base p.1) = s₀
      rw [h, hm₁]
    · change m (X.base p.2, X.base p.1) = s₀
      rw [h, hm₂]
  have hgq : Function.FactorsThrough g q := fun p p' h ↦ by
    rcases (isCollapse_sphereAdd (φ.restrictScalars ℝ)).eq_of_map_eq _ _ h with h | ⟨h, h'⟩
    · rw [Prod.swap_injective h]
    · rw [hg p h.symm, hg p' h'.symm]
  let M : C(OnePoint W, S) := hq.lift g hgq
  have hM (p : OnePoint V × OnePoint V) : M (q p) = g p :=
    congrArg (fun k : C(_, S) ↦ k p) (hq.lift_comp g hgq)
  have hM' : M ∞ = s₀ := (hM (∞, ∞)).trans (hg _ (.inl rfl))
  -- the class on `S^W` is the Bott class
  have h3 : pull q (pull M w) = pull ContinuousMap.fst (sphereBottK V) *
      pull ContinuousMap.snd (sphereBottK V) := by
    have h4 : M.comp q = m.comp ((X.base.comp ContinuousMap.snd).prodMk
        (X.base.comp ContinuousMap.fst)) := ContinuousMap.ext hM
    rw [pull_pull_apply, h4, ← pull_pull_apply, hw, map_mul, pull_pull_apply, pull_pull_apply,
      mul_comm, ← hx, pull_pull_apply, pull_pull_apply]
    rfl
  have h5 : pull M w = sphereBottK W := by
    have h6 : K.rankAt (∞ : OnePoint W) (pull M w) = 0 := by
      have h7 : (∞ : OnePoint W) = q (∞, ∞) := rfl
      rw [h7, ← K.rankAt_pull, h3, map_mul, K.rankAt_pull]
      exact mul_eq_zero_of_left rankAt_infty_sphereBottK _
    obtain ⟨n, hn⟩ := exists_eq_smul_sphereBottK h6
    have h8 : n = 1 := smul_mul_sphereBottK_injective (U := V) (V := V) (by
      change n • _ = (1 : ℤ) • _
      rw [one_smul, ← pull_sphereAdd_sphereBottK φ, ← map_zsmul, ← hn]
      exact h3.trans (pull_sphereAdd_sphereBottK φ).symm)
    rw [hn, h8, one_smul]
  have h9 : m.comp (D.fst.prodMk D.snd) = M.comp D.toSmash := by
    ext1 t
    change m (D.fst t, D.snd t) = M (D.toSmash t)
    by_cases ht : t ∈ D.carrier
    · obtain ⟨v₁, v₂, e₁, e₂, e₃⟩ := D.of_mem t ht
      rw [e₁, e₂, e₃]
      exact (hM (v₂, v₁)).symm
    · obtain ⟨e₁, e₂⟩ := D.of_notMem t ht
      rw [e₁, hM']
      rcases e₂ with e₂ | e₂
      · rw [e₂, hm₂]
      · rw [e₂, hm₁]
  have e₁ : x = pull D.fst x := by
    rw [pull_eq_of_homotopic D.fst_homotopic, pull_id, RingHom.id_apply]
  have e₂ : x = pull D.snd x := by
    rw [pull_eq_of_homotopic D.snd_homotopic, pull_id, RingHom.id_apply]
  rw [← h5, pull_pull_apply, ← h9, ← pull_pull_apply, hw, map_mul, pull_pull_apply,
    pull_pull_apply]
  exact congrArg₂ (· * ·) e₁ e₂

end TwoCellSpace

/-- **Hopf invariant one in K-theory** (Adams–Atiyah). Let `S^V → Y → Y / S^V = S^W` be a pair of
compact Hausdorff spaces with `dim W = 2 dim V > 0`, and let `x ∈ K(Y)` be a class which restricts
to the Bott class of `S^V`. If `x²` is an odd multiple of the pullback of the Bott class of `S^W`,
then the complex dimension of `V` is `1`, `2` or `4`. -/
theorem finrank_eq_of_sq_eq {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [Nontrivial V] {j : C(OnePoint V, Y)} {c : C(Y, OnePoint W)}
    (hVW : finrank ℂ W = 2 * finrank ℂ V) (hj : Function.Injective j)
    (hc : IsCollapse c (range j) ∞) {x : K Y} (hx : pull j x = sphereBottK V) {d : ℤ}
    (hd : Odd d) (hsq : x * x = d • pull c (sphereBottK W)) :
    finrank ℂ V = 1 ∨ finrank ℂ V = 2 ∨ finrank ℂ V = 4 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ _
  have : ProperSpace W := FiniteDimensional.proper ℂ _
  let k := finrank ℂ V
  have hk : 1 ≤ k := finrank_pos
  have hV : finrank ℝ V = 2 * k := finrank_real_of_complex V
  let p₀ : Y := j ∞
  have hinj := pull_injective_of_evenSphere hV hj hc
  let y : K Y := pull c (sphereBottK W)
  have hx0 : x ∈ Ktilde p₀ := by
    change K.rankAt p₀ x = 0
    rw [← K.rankAt_pull, hx, rankAt_sphereBottK]
  have hy0 : y ∈ Ktilde p₀ := by
    change K.rankAt p₀ y = 0
    rw [K.rankAt_pull, hc.map_eq _ ⟨∞, rfl⟩]
    exact rankAt_infty_sphereBottK
  have hjy : pull j y = 0 := by
    have h : c.comp j =
        (ContinuousMap.const PUnit.{1} ∞).comp (ContinuousMap.const _ PUnit.unit) := by
      ext1 u
      exact hc.map_eq _ ⟨u, rfl⟩
    rw [pull_pull_apply, h, ← pull_pull_apply,
      (rankAt_eq_zero_iff ∞ (sphereBottK W)).1 rankAt_infty_sphereBottK]
    exact map_zero _
  have hex (a : K Y) (ha : pull j a = 0) : ∃ n : ℤ, a = n • y := by
    obtain ⟨z, hz, rfl⟩ := exists_pull_eq_of_isCollapse ∞ hj hc ha
    obtain ⟨n, rfl⟩ := exists_eq_smul_sphereBottK hz
    exact ⟨n, map_zsmul _ _ _⟩
  have hψ (p : ℕ) [Fact p.Prime] : ∃ n : ℤ, adamsPsi p x = (p : ℤ) ^ k • x + n • y := by
    obtain ⟨n, hn⟩ := hex (adamsPsi p x - (p : ℤ) ^ k • x) (by
      rw [map_sub, map_zsmul, pull_adamsPsi, hx, adamsPsi_sphereBottK V p rfl hk, sub_self])
    exact ⟨n, by rw [← hn, add_sub_cancel]⟩
  have hψy (p : ℕ) [Fact p.Prime] : adamsPsi p y = (p : ℤ) ^ (2 * k) • y := by
    rw [← pull_adamsPsi, adamsPsi_sphereBottK _ p hVW (by omega), map_zsmul]
  -- the basis of the reduced group
  let X : Ktilde p₀ := ⟨x, hx0⟩
  let Z : Ktilde p₀ := ⟨y, hy0⟩
  have hli : LinearIndependent ℤ ![X, Z] := by
    refine LinearIndependent.pair_iff.2 fun m n h ↦ ?_
    have h1 : m • x + n • y = 0 := congrArg Subtype.val h
    have h2 := congrArg (pull j) h1
    rw [map_add, map_zsmul, map_zsmul, hjy, hx, smul_zero, add_zero, map_zero] at h2
    have hm : m = 0 := smul_sphereBottK_injective (V := V) (h2.trans (zero_smul ℤ _).symm)
    rw [hm, zero_smul, zero_add, ← map_zsmul, ← map_zero (pull c)] at h1
    exact ⟨hm, smul_sphereBottK_injective (V := W) ((hinj h1).trans (zero_smul ℤ _).symm)⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![X, Z]) := by
    rintro ⟨a, ha⟩ -
    have h1 : K.rankAt (∞ : OnePoint V) (pull j a) = 0 := by
      rw [K.rankAt_pull]
      exact ha
    obtain ⟨m, hm⟩ := exists_eq_smul_sphereBottK h1
    obtain ⟨n, hn⟩ := hex (a - m • x) (by rw [map_sub, map_zsmul, hx, hm, sub_self])
    have h2 : (⟨a, ha⟩ : Ktilde p₀) = m • X + n • Z :=
      Subtype.ext ((sub_eq_iff_eq_add'.1 hn))
    rw [h2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Basis (Fin 2) ℤ (Ktilde p₀) := Basis.mk hli hsp
  have hb0 : b 0 = X := congrFun (Basis.coe_mk hli hsp) 0
  have hb1 : b 1 = Z := congrFun (Basis.coe_mk hli hsp) 1
  let ψ (p : ℕ) [Fact p.Prime] : Ktilde p₀ →+ Ktilde p₀ :=
    { toFun := fun a ↦ ⟨adamsPsi p a, rankAt_adamsPsi_eq_zero a.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  obtain ⟨b₂, hb₂⟩ := hψ 2
  obtain ⟨b₃, hb₃⟩ := hψ 3
  refine TauCeti.eq_one_or_eq_two_or_eq_four_of_adamsOperation b (r := k) (h := d) hd
    (b₂ := b₂) (b₃ := b₃) (ψ₂ := ψ 2) (ψ₃ := ψ 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hb0, hb1]
    exact Subtype.ext hsq
  · rw [hb0, hb1]
    exact Subtype.ext hb₂
  · rw [hb1]
    exact Subtype.ext (hψy 2)
  · rw [hb0, hb1]
    exact Subtype.ext hb₃
  · rw [hb1]
    exact Subtype.ext (hψy 3)
  · rw [hb0]
    exact Subtype.ext (adamsPsi_comm (by norm_num) x)
  · obtain ⟨c, hc⟩ := exists_adamsPsi_sub_pow_eq (p := 2) x
    rw [sq] at hc
    have hc0 : c ∈ Ktilde p₀ := by
      have h1 := congrArg (K.rankAt p₀) hc
      rw [map_sub, map_mul, rankAt_adamsPsi_eq_zero hx0, mem_Ktilde.1 hx0, zero_mul, sub_zero,
        map_zsmul, smul_eq_mul] at h1
      exact mem_Ktilde.2 (by simpa using h1.symm)
    refine ⟨⟨c, hc0⟩, ?_⟩
    rw [hb0]
    exact Subtype.ext hc

/-- **The parity of the degree.** Let `F : T → S^W`, `S^W = S^V ∧ S^V`, be the map which describes
the reduced diagonal of `T`, and suppose that `F` is homotopic to `f ∘ c`, where `c : T → S^W` is
the collapse of `S^V` and `f` is a pointed self-map of `S^W`. If `dim V` is not `1`, `2` or `4`,
then the degree of `f` is even. -/
theorem TwoCellSpace.even_onePointDegree {E T : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace T] [T2Space T] [CompactSpace T] [Nontrivial V]
    (X : TwoCellSpace V E T) (φ : (V × V) ≃ₗ[ℂ] W) (D : X.Diagonal (φ.restrictScalars ℝ))
    {c : C(T, OnePoint W)} (hc : IsCollapse c (range X.base) ∞) {f : C(OnePoint W, OnePoint W)}
    (hf : f ∞ = ∞) (hF : D.toSmash.Homotopic (f.comp c)) (hd₁ : finrank ℂ V ≠ 1)
    (hd₂ : finrank ℂ V ≠ 2) (hd₄ : finrank ℂ V ≠ 4) : Even (onePointDegree f) := by
  by_contra h
  have h3 : finrank ℂ W = 2 * finrank ℂ V := by rw [← φ.finrank_eq, finrank_prod, two_mul]
  obtain ⟨x, hx⟩ := pull_surjective_of_evenSphere (l := finrank ℂ W) (finrank_real_of_complex W)
    X.base_injective hc (sphereBottK V)
  have h4 := X.sq_eq_pull φ D hx
  rw [pull_eq_of_homotopic hF, ← pull_pull_apply, pull_sphereBottK_of_map_infty f hf,
    map_zsmul] at h4
  rcases finrank_eq_of_sq_eq h3 X.base_injective hc hx (Int.not_even_iff_odd.1 h) h4 with h | h | h
  exacts [hd₁ h, hd₂ h, hd₄ h]

end TopComb.KTheory
