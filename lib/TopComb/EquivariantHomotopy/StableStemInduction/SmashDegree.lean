module

public import TopComb.EquivariantHomotopy.StableStem.DegreeHom
public import TopComb.EquivariantHomotopy.StableStemInduction.SmashInduction

/-!
# The degree of a finite smash product of self-maps of spheres

Let `E_i`, `i ∈ ι`, be finitely many complex representations of a group `G`. The sphere of `⨁ E_i`
is the smash product of the spheres of the `E_i`, and pointed `G`-maps `f_i : S^{E_i} → S^{E_i}`
have a smash product `⋀ f_i`. The degrees of the fixed point maps satisfy
`deg (⋀ f_i)^H = ∏ deg (f_i)^H` if `E_i^H ≠ 0` for all `i`. This is used for the degrees of the
multiplicative induction in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(2.17),
p. 245.

* `TopComb.spherePiProj`: the map `∏ S^{E_i} → S^{⨁ E_i}`.
* `TopComb.spherePiMap`: the smash product of the maps `f_i`.
* `TopComb.sphereFixedDegree_spherePiMap`: the product formula for the degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### The sphere of a finite direct sum -/

section Proj

variable {ι : Type*} {E : ι → Type*}

open scoped Classical in
/-- **The projection** `∏ S^{E_i} → S^{⨁ E_i}`: a family of vectors is sent to itself, and a family
with a member `∞` is sent to `∞`. -/
def spherePiProj (y : ∀ i, OnePoint (E i)) : OnePoint (∀ i, E i) :=
  if h : ∃ v : ∀ i, E i, (fun i ↦ (v i : OnePoint (E i))) = y then
    (h.choose : OnePoint (∀ i, E i)) else ∞

theorem spherePiProj_coe (v : ∀ i, E i) :
    spherePiProj (fun i ↦ (v i : OnePoint (E i))) = (v : OnePoint (∀ i, E i)) := by
  have h : ∃ v' : ∀ i, E i, (fun i ↦ (v' i : OnePoint (E i))) = fun i ↦ (v i : OnePoint (E i)) :=
    ⟨v, rfl⟩
  rw [spherePiProj, dite_eq_left h]
  exact congrArg OnePoint.some (funext fun i ↦ OnePoint.coe_injective (congrFun h.choose_spec i))

theorem spherePiProj_infty {y : ∀ i, OnePoint (E i)} (hy : ∃ i, y i = ∞) : spherePiProj y = ∞ :=
  dite_eq_right fun ⟨_, hv⟩ ↦ hy.elim fun i hi ↦
    OnePoint.coe_ne_infty _ ((congrFun hv i).trans hi)

/-- A family of points of the spheres `S^{E_i}` has a member `∞`, or it is a family of vectors. -/
theorem exists_infty_or_exists_pi (y : ∀ i, OnePoint (E i)) :
    (∃ i, y i = ∞) ∨ ∃ v : ∀ i, E i, y = fun i ↦ (v i : OnePoint (E i)) := by
  by_cases h : ∃ i, y i = ∞
  · exact .inl h
  · choose v hv using fun i ↦ OnePoint.ne_infty_iff_exists.1 fun hi ↦ h ⟨i, hi⟩
    exact .inr ⟨v, funext fun i ↦ (hv i).symm⟩

theorem spherePiProj_smul {G : Type*} [Group G] [∀ i, MulAction G (E i)] (g : G)
    (y : ∀ i, OnePoint (E i)) : spherePiProj (g • y) = g • spherePiProj y := by
  rcases exists_infty_or_exists_pi y with ⟨i, hi⟩ | ⟨v, rfl⟩
  · rw [spherePiProj_infty ⟨i, hi⟩]
    exact spherePiProj_infty ⟨i, congrArg (g • ·) hi⟩
  · rw [spherePiProj_coe]
    exact spherePiProj_coe (g • v)

variable [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)] [∀ i, LocallyCompactSpace (E i)]
  [Finite ι] [Nonempty ι]

/-- The sphere of a finite direct sum is the smash product of the spheres of the summands: the map
`∏ S^{E_i} → S^{⨁ E_i}` collapses the families with a member `∞`. -/
theorem isCollapse_spherePiProj :
    IsCollapse (spherePiProj : (∀ i, OnePoint (E i)) → OnePoint (∀ i, E i)) {y | ∃ i, y i = ∞}
      ∞ := by
  have hj : IsOpenEmbedding fun (v : ∀ i, E i) i ↦ (v i : OnePoint (E i)) :=
    IsOpenEmbedding.piMap (B := fun i ↦ OnePoint (E i)) fun i ↦ OnePoint.isOpenEmbedding_coe
  have hr : range (fun (v : ∀ i, E i) i ↦ (v i : OnePoint (E i))) = {y | ∃ i, y i = ∞}ᶜ := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩ ⟨i, hi⟩
      exact OnePoint.coe_ne_infty _ hi
    · intro hy
      obtain ⟨v, rfl⟩ := (exists_infty_or_exists_pi y).resolve_left hy
      exact ⟨v, rfl⟩
  have h := isCollapse_of_isOpenEmbedding hj (q := spherePiProj) (by
      rw [hr, compl_compl]
      exact ⟨fun _ ↦ ∞, Classical.arbitrary ι, rfl⟩) spherePiProj_coe fun y hy ↦
      spherePiProj_infty (not_not.1 fun hy' ↦ hy (hr ▸ hy'))
  rwa [hr, compl_compl] at h

end Proj

/-! ### The smash product of a finite family of maps -/

section Maps

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  [∀ i, DistribMulAction G (E i)]

omit [Fintype ι] [Nonempty ι] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] in
theorem spherePiProj_map_of_mem (f : ∀ i, SphereSelfMap G (E i)) :
    ∀ y ∈ {y : ∀ i, OnePoint (E i) | ∃ i, y i = ∞}, spherePiProj (fun i ↦ (f i).1 (y i)) = ∞ :=
  fun _ ⟨i, hi⟩ ↦ spherePiProj_infty ⟨i, (congrArg (f i).1 hi).trans (f i).2⟩

theorem isCollapse_spherePiProj_complex :
    IsCollapse (spherePiProj : (∀ i, OnePoint (E i)) → OnePoint (∀ i, E i)) {y | ∃ i, y i = ∞}
      ∞ :=
  haveI := fun i ↦ FiniteDimensional.proper ℂ (E i)
  isCollapse_spherePiProj

/-- **The smash product** `⋀ f_i : S^{⨁ E_i} → S^{⨁ E_i}` of a finite family of pointed `G`-maps
`f_i : S^{E_i} → S^{E_i}`. -/
def spherePiMap (f : ∀ i, SphereSelfMap G (E i)) : SphereSelfMap G (∀ i, E i) :=
  ⟨⟨⟨isCollapse_spherePiProj_complex.desc fun y ↦ spherePiProj fun i ↦ (f i).1 (y i),
      (isCollapse_spherePiProj_complex.continuous_desc (T := Unit)
        (f := fun _ y ↦ spherePiProj fun i ↦ (f i).1 (y i)) (fun _ ↦ spherePiProj_map_of_mem f)
        (isCollapse_spherePiProj_complex.isQuotientMap.continuous.comp (continuous_pi fun i ↦
          (f i).1.continuous.comp ((continuous_apply i).comp continuous_snd)))).comp
        (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩,
      fun g z ↦ by
        obtain ⟨y, rfl⟩ := isCollapse_spherePiProj_complex.isQuotientMap.surjective z
        let F (y : ∀ i, OnePoint (E i)) : OnePoint (∀ i, E i) :=
          spherePiProj fun i ↦ (f i).1 (y i)
        have hF : ∀ y ∈ {y : ∀ i, OnePoint (E i) | ∃ i, y i = ∞}, F y = ∞ :=
          spherePiProj_map_of_mem f
        change isCollapse_spherePiProj_complex.desc F (g • spherePiProj y) =
          g • isCollapse_spherePiProj_complex.desc F (spherePiProj y)
        rw [← spherePiProj_smul, IsCollapse.desc_apply _ hF, IsCollapse.desc_apply _ hF,
          ← spherePiProj_smul]
        exact congrArg spherePiProj (funext fun i ↦ (f i).1.map_smul g (y i))⟩,
    isCollapse_spherePiProj_complex.desc_base (spherePiProj_map_of_mem f)
      ⟨fun _ ↦ ∞, Classical.arbitrary ι, rfl⟩⟩

theorem spherePiMap_proj (f : ∀ i, SphereSelfMap G (E i)) (y : ∀ i, OnePoint (E i)) :
    (spherePiMap f).1 (spherePiProj y) = spherePiProj fun i ↦ (f i).1 (y i) :=
  isCollapse_spherePiProj_complex.desc_apply (spherePiProj_map_of_mem f) y

/-- Two pointed self-maps of `S^{⨁ E_i}` which agree on families of points are equal. -/
theorem spherePi_ext {F F' : SphereSelfMap G (∀ i, E i)}
    (h : ∀ y, F.1 (spherePiProj y) = F'.1 (spherePiProj y)) : F = F' :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨y, rfl⟩ := isCollapse_spherePiProj_complex.isQuotientMap.surjective z
    exact h y)

theorem spherePiMap_id : spherePiMap (fun i ↦ (.id G ∞ : SphereSelfMap G (E i))) = .id G ∞ :=
  spherePi_ext fun y ↦ spherePiMap_proj _ y

theorem spherePiMap_comp (f f' : ∀ i, SphereSelfMap G (E i)) :
    spherePiMap (fun i ↦ (f i).comp (f' i)) = (spherePiMap f).comp (spherePiMap f') :=
  spherePi_ext fun y ↦ by
    rw [PointedEquivariantMap.comp_apply, spherePiMap_proj, spherePiMap_proj, spherePiMap_proj]
    rfl

end Maps

/-! ### The degree -/

section Degree

variable {G : Type} [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  [∀ i, DistribMulAction G (E i)] [∀ i, SMulCommClass G ℂ (E i)]

omit [Fintype ι] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, DistribMulAction G (E i)]
  [∀ i, SMulCommClass G ℂ (E i)] in
variable (E) in
/-- The decomposition `E_i ⊕ ⨁_{j ≠ i} E_j ≅ ⨁ E_j`. -/
def piSplitIso (i : ι) : (E i × ∀ j : {j // j ≠ i}, E j) ≃ₗ[ℂ] ∀ j, E j :=
  ({ Equiv.piSplitAt i E with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl } : (∀ j, E j) ≃ₗ[ℂ] E i × ∀ j : {j // j ≠ i}, E j).symm

omit [Fintype ι] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, SMulCommClass G ℂ (E i)] in
theorem piSplitIso_smul (i : ι) (g : G) (p : E i × ∀ j : {j // j ≠ i}, E j) :
    piSplitIso E i (g • p) = g • piSplitIso E i p := by
  obtain ⟨v, rfl⟩ := (piSplitIso E i).symm.surjective p
  rw [LinearEquiv.apply_symm_apply]
  exact (piSplitIso E i).apply_symm_apply (g • v)

omit [∀ i, FiniteDimensional ℂ (E i)] [∀ i, DistribMulAction G (E i)]
  [∀ i, SMulCommClass G ℂ (E i)] in
/-- The projection `∏ S^{E_j} → S^{⨁ E_j}` in terms of the decomposition `E_i ⊕ ⨁_{j ≠ i} E_j`. -/
theorem spherePiProj_eq_sphereAdd (i : ι) (y : ∀ j, OnePoint (E j)) :
    spherePiProj y = sphereAdd ((piSplitIso E i).restrictScalars ℝ)
      (y i, spherePiProj fun j : {j // j ≠ i} ↦ y j) := by
  rcases exists_infty_or_exists_pi y with ⟨j, hj⟩ | ⟨v, rfl⟩
  · rw [spherePiProj_infty ⟨j, hj⟩]
    refine ((sphereAdd_eq_infty_iff _ _).2 ?_).symm
    by_cases h : j = i
    · subst h
      exact .inl hj
    · exact .inr (spherePiProj_infty ⟨⟨j, h⟩, hj⟩)
  · rw [spherePiProj_coe, spherePiProj_coe (E := fun j : {j // j ≠ i} ↦ E j) fun j ↦ v j]
    exact congrArg OnePoint.some ((piSplitIso E i).apply_symm_apply v).symm

variable [Nonempty ι]

omit [∀ i, SMulCommClass G ℂ (E i)] in
/-- The smash product of the map `f` on `S^{E_i}` with the identities of the other spheres is
`f ∧ id`. -/
theorem spherePiMap_update (i : ι) (f : SphereSelfMap G (E i)) :
    spherePiMap (Function.update (fun j ↦ (.id G ∞ : SphereSelfMap G (E j))) i f) =
      sphereSmash ((piSplitIso E i).restrictScalars ℝ) (piSplitIso_smul i) f (.id G ∞) := by
  refine spherePi_ext fun y ↦ ?_
  refine (spherePiMap_proj _ y).trans ((spherePiProj_eq_sphereAdd i _).trans ?_)
  rw [spherePiProj_eq_sphereAdd i y]
  refine Eq.trans ?_ (sphereSmash_sphereAdd ((piSplitIso E i).restrictScalars ℝ)
    (piSplitIso_smul i) f (.id G ∞) _).symm
  refine congrArg (sphereAdd ((piSplitIso E i).restrictScalars ℝ)) (Prod.ext ?_ ?_)
  · exact congrArg (fun F : SphereSelfMap G (E i) ↦ F.1 (y i))
      (Function.update_self (β := fun j ↦ SphereSelfMap G (E j)) i f _)
  · refine congrArg spherePiProj (funext fun j ↦ ?_)
    exact congrArg (fun F : SphereSelfMap G (E j) ↦ F.1 (y j))
      (Function.update_of_ne (β := fun j ↦ SphereSelfMap G (E j)) j.2 f _)

attribute [local instance] realSMulCommClass_of_complex

/-- **The degree of a finite smash product** of pointed `G`-maps `f_i : S^{E_i} → S^{E_i}`:
`deg (⋀ f_i)^H = ∏ deg (f_i)^H`, if `E_i^H ≠ 0` for all `i`. -/
theorem sphereFixedDegree_spherePiMap (f : ∀ i, SphereSelfMap G (E i)) {H : Subgroup G}
    (hH : ∀ i, 0 < finrank ℝ (repFixed (E i) H)) :
    0 < finrank ℝ (repFixed (∀ i, E i) H) ∧
      sphereFixedDegree (spherePiMap f) H = ∏ i, sphereFixedDegree (f i) H := by
  have hpos : 0 < finrank ℝ (repFixed (∀ i, E i) H) := by
    let i := Classical.arbitrary ι
    let l : repFixed (E i) H →ₗ[ℝ] repFixed (∀ i, E i) H :=
      { toFun := fun v ↦ ⟨Pi.single i v.1, fun g hg ↦ by
          rw [← Pi.single_smul, v.2 g hg]⟩
        map_add' := fun v w ↦ Subtype.ext (Pi.single_add i v.1 w.1)
        map_smul' := fun c v ↦ Subtype.ext (Pi.single_smul i c v.1) }
    exact (hH i).trans_le (LinearMap.finrank_le_finrank_of_injective (f := l) fun v w h ↦
      Subtype.ext (Pi.single_injective i (congrArg Subtype.val h)))
  refine ⟨hpos, ?_⟩
  have key (s : Finset ι) : sphereFixedDegree (spherePiMap fun i ↦ if i ∈ s then f i else .id G ∞)
      H = ∏ i ∈ s, sphereFixedDegree (f i) H := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun i ↦ if i ∈ (∅ : Finset ι) then f i else .id G ∞) = fun _ ↦ .id G ∞ :=
        funext fun i ↦ ite_eq_right (Finset.notMem_empty i)
      rw [h0, spherePiMap_id, Finset.prod_empty]
      refine sphereFixedDegree_id ?_
      obtain ⟨k, hk⟩ := even_finrank_repFixed (E := ∀ i, E i) H
      omega
    | insert a s ha ih =>
      have h1 : (fun i ↦ if i ∈ insert a s then f i else .id G ∞) = fun i ↦
          (Function.update (fun j ↦ (.id G ∞ : SphereSelfMap G (E j))) a (f a) i).comp
            (if i ∈ s then f i else .id G ∞) := by
        funext i
        by_cases h : i = a
        · subst h
          rw [ite_eq_left (Finset.mem_insert_self i s), ite_eq_right ha, Function.update_self]
          rfl
        · rw [Function.update_of_ne h]
          simp only [Finset.mem_insert, h, false_or]
          rfl
      rw [h1, spherePiMap_comp, sphereFixedDegree_comp, ih, Finset.prod_insert ha,
        spherePiMap_update]
      exact congrArg (· * _) (sphereFixedDegree_smash_id (piSplitIso E a) (piSplitIso_smul a)
        (f a) (hH a))
  have h := key Finset.univ
  simpa only [Finset.mem_univ, ite_true] using h

end Degree

end TopComb
