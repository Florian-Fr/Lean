module

public import KushkuleyBalanov.Chapter3.StratumInduction

/-!
# Chapter 3, §3.4. Orbit-type induction on fixed cylinders

In the induction for Lemma 3.8 the prescribed part of a fixed cylinder
consists of its ends and the cylinder on a closed subspace of the fixed set.
Its complement has free Weyl action. The relative extension hypothesis is
expressed on such cylinders, keeping each restriction and its orbit count.
-/

@[expose] public section

open Set MulAction TopComb unitInterval

namespace KushkuleyBalanov

attribute [local instance] homotopyAction

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
  {H : Subgroup G} {A D : Set X}

/-- The Weyl action is free off the trace of the prescribed domain. -/
theorem weyl_free_of_outside_stage (hh : higherIsotropy X H ⊆ D)
    (x : fixedSubMulAction H X) (hx : (x : X) ∉ D) (q : WeylGroup H) (hq : q • x = x) :
    q = 1 := by
  induction q using QuotientGroup.induction_on with | H a =>
  have ha : (a : G) ∈ stabilizer G (x : X) := congrArg Subtype.val hq
  rw [stabilizer_eq_of_outside_stage hh x hx] at ha
  exact (QuotientGroup.eq_one_iff a).mpr ha

/-- Invariance of the prescribed domain restricts to Weyl invariance on
each fixed set. -/
theorem weyl_invariant_trace (hi : ∀ g : G, ∀ x ∈ D, g • x ∈ D) (H : Subgroup G)
    (q : WeylGroup H) (x : fixedSubMulAction H X) (hx : (x : X) ∈ D) :
    ((q • x : fixedSubMulAction H X) : X) ∈ D :=
  QuotientGroup.induction_on q fun a => hi a.val _ hx

private theorem midtime_off_ends :
    ∃ t : I, ¬(t = 0 ∨ t = 1) := by
  refine ⟨⟨1 / 2, by constructor <;> norm_num⟩, ?_⟩
  rintro (h | h) <;> have := congrArg Subtype.val h <;> norm_num at this

/-- The points of a fixed cylinder have the same orbit types as their bases. -/
theorem cylinder_orbitTypes (G : Type*) [Group G] [MulAction G X] (A : Set X) :
    orbitTypeOf G '' (cylinderDataSet A)ᶜ = orbitTypeOf G '' Aᶜ := by
  ext T
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, fun hx => hp (Or.inl hx),
      congrArg OrbitType.mk (stabilizer_homotopyAction G p).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := midtime_off_ends
    exact ⟨(x, t), fun h => ht (h.resolve_left hx),
      congrArg OrbitType.mk (stabilizer_homotopyAction G (x, t))⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- With trivial action on time, the fixed set of the cylinder is the
cylinder on the fixed set. -/
def fixedCylinderHomeomorph (H : Subgroup G) (X : Type*) [TopologicalSpace X] [MulAction G X] :
    fixedSubMulAction H (X × I) ≃ₜ fixedSubMulAction H X × I where
  toFun p := (⟨p.val.1, fun g hg => congrArg Prod.fst (p.2 g hg)⟩, p.val.2)
  invFun p := ⟨(p.1.val, p.2), fun g hg => Prod.ext (p.1.2 g hg) rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _

/-- The identification of fixed cylinders respects the Weyl action. -/
theorem fixedCylinderHomeomorph_smul (q : WeylGroup H) (p : fixedSubMulAction H (X × I)) :
    fixedCylinderHomeomorph H X (q • p) = q • fixedCylinderHomeomorph H X p :=
  QuotientGroup.induction_on q fun _ => rfl

/-- A fixed-cylinder map written as a map on the fixed set of the
ambient cylinder. -/
def fixedCylinderMap (u : C(↥(fixedSubMulAction H X) × I, fixedSubMulAction H Y)) :
    C(fixedSubMulAction H (X × I), fixedSubMulAction H Y) :=
  u.comp ⟨_, (fixedCylinderHomeomorph H X).continuous⟩

variable [Zero Y]

/-- Weyl orbits of zeros off the prescribed part of the fixed cylinder. -/
def fixedCylinderZeroOrbits (D : Set X)
    (u : C(↥(fixedSubMulAction H X) × I, fixedSubMulAction H Y)) :
    Set (orbitRel.Quotient (WeylGroup H) (fixedSubMulAction H X × I)) :=
  Quotient.mk (orbitRel (WeylGroup H) _) ''
    {p | (p.1.val, p.2) ∉ cylinderDataSet D ∧ (u p : Y) = 0}

/-- Transport of the orbit count from fixed cylinder coordinates. -/
theorem fixedCylinderZeroOrbits_ncard (D : Set X)
    (u : C(↥(fixedSubMulAction H X) × I, fixedSubMulAction H Y)) :
    (fixedCylinderZeroOrbits D u).ncard =
      (fixedTraceOrbits (cylinderDataSet D) (fixedCylinderMap u) {0}).ncard := by
  let e := fixedCylinderHomeomorph H X
  let j : orbitRel.Quotient (WeylGroup H) (fixedSubMulAction H (X × I)) →
      orbitRel.Quotient (WeylGroup H) (fixedSubMulAction H X × I) :=
    Quotient.map e fun {x y} h => by
      obtain ⟨q, hq⟩ := orbitRel_apply.mp h
      exact orbitRel_apply.mpr ⟨q, (fixedCylinderHomeomorph_smul q y).symm.trans (congrArg e hq)⟩
  suffices BijOn j (fixedTraceOrbits (cylinderDataSet D) (fixedCylinderMap u) {0})
      (fixedCylinderZeroOrbits D u) from this.ncard_eq.symm
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨e x, hx, rfl⟩
  constructor
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    have hxy : orbitRel (WeylGroup H) _ (e x) (e y) := Quotient.exact h
    obtain ⟨q, hq⟩ := orbitRel_apply.mp hxy
    exact Quotient.sound (orbitRel_apply.mpr
      ⟨q, e.injective ((fixedCylinderHomeomorph_smul q y).trans hq)⟩)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨e.symm p, hp, rfl⟩, rfl⟩

/-- A condition on fixed-cylinder restrictions and their orbit counts. -/
def onFixedCylinder
    (R : ∀ K : Subgroup G, C(↥(fixedSubMulAction K X) × I, fixedSubMulAction K Y) → ℕ → Prop)
    (H : Subgroup G) (v : C(fixedSubMulAction H (X × I), fixedSubMulAction H Y)) :
    ℕ → Prop :=
  R H (v.comp ⟨_, (fixedCylinderHomeomorph H X).symm.continuous⟩)

/-- The relative problem on a fixed cylinder in Lemma 3.8. The prescribed
part consists of the ends and the cylinder over the trace of D. Only a free
Weyl complement is needed. The count refers to Weyl orbits in this complement. -/
def HasFixedCylinderSteps (f : C(cylinderDataSet A, Y))
    (R : ∀ K : Subgroup G, C(↥(fixedSubMulAction K X) × I, fixedSubMulAction K Y) → ℕ → Prop) :
    Prop :=
  ∀ (D : Set X), StratumStageFrom G A D → A ⊆ D → IsClosed D → (∀ g : G, ∀ x ∈ D, g • x ∈ D) →
  ∀ d : C(cylinderDataSet D, Y),
    (∀ (g : G) (x y : cylinderDataSet D), y.val = g • x.val → d y = g • d x) →
    (∀ (x : cylinderDataSet A) (y : cylinderDataSet D), y.val = x.val → d y = f x) →
    HasTypeModels (cylinderDataSet A) {0} (onFixedCylinder R) (cylinderDataSet D) d →
  ∀ H : Subgroup G, H ∈ stabilizer G '' Dᶜ → higherIsotropy X H ⊆ D →
    (∀ x : fixedSubMulAction H X, (x : X) ∉ D → ∀ q : WeylGroup H, q • x = x → q = 1) →
  ∃ u : C(↥(fixedSubMulAction H X) × I, fixedSubMulAction H Y),
    (∀ (q : WeylGroup H) x t, u (q • x, t) = q • u (x, t)) ∧
    (∀ (x : fixedSubMulAction H X) t (h : (x.val, t) ∈ cylinderDataSet D),
      (u (x, t) : Y) = d ⟨_, h⟩) ∧
    {p | (p.1.val, p.2) ∉ cylinderDataSet D ∧ (u p : Y) = 0}.Finite ∧
    R H u (fixedCylinderZeroOrbits D u).ncard

variable {R : ∀ K : Subgroup G, C(↥(fixedSubMulAction K X) × I, fixedSubMulAction K Y) → ℕ → Prop}
  {f : C(cylinderDataSet A, Y)}

/-- Transfer Weyl maps and orbit counts on the fixed cylinders to the
induction with fixed-set models. -/
theorem HasFixedCylinderSteps.typeModelSteps (hs : HasFixedCylinderSteps f R) :
    HasTypeModelSteps f {0} (onFixedCylinder R) := by
  intro C hc hac hcl hci d he hprev hmod H hH hh
  obtain ⟨D, hd, rfl⟩ := hc.cylinder
  obtain ⟨t, ht⟩ := midtime_off_ends
  have hmem (x : X) : (x, t) ∈ cylinderDataSet D ↔ x ∈ D :=
    ⟨fun h => h.resolve_right ht, fun h => Or.inl h⟩
  have had : A ⊆ D := fun x hx => (hmem x).mp (hac (Or.inl hx))
  have hdc : IsClosed D := by
    rw [show D = (fun x => (x, t)) ⁻¹' cylinderDataSet D from Set.ext fun x => (hmem x).symm]
    exact hcl.preimage (continuous_id.prodMk continuous_const)
  have hdi (g : G) (x : X) (hx : x ∈ D) : g • x ∈ D :=
    (hmem _).mp (hci g _ ((hmem x).mpr hx))
  have hstab : H ∈ stabilizer G '' Dᶜ := by
    obtain ⟨p, hp, hp'⟩ := hH
    exact ⟨p.1, fun h => hp (Or.inl h), (stabilizer_homotopyAction G p).symm.trans hp'⟩
  have hgt : higherIsotropy X H ⊆ D := by
    intro x hx
    apply (hmem x).mp
    apply hh
    change H < stabilizer G (x, t)
    rw [stabilizer_homotopyAction]
    exact hx
  obtain ⟨u, hu, hmatch, hfin, hR⟩ := hs D hd had hdc hdi d he hprev hmod H hstab hgt
    (weyl_free_of_outside_stage hgt)
  refine ⟨fixedCylinderMap u, ?_, ?_, ?_, ?_⟩
  · intro q p
    change u (fixedCylinderHomeomorph H X (q • p)) = q • u (fixedCylinderHomeomorph H X p)
    rw [fixedCylinderHomeomorph_smul]
    exact hu _ _ _
  · rintro p ⟨y, hy⟩ hp
    change p.val = y at hp
    subst y
    exact hmatch _ _ hy
  · exact hfin.preimage (fixedCylinderHomeomorph H X).injective.injOn
  · rw [fixedCylinderZeroOrbits_ncard] at hR
    exact hR

variable [Finite G] [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **Conditional step for Lemma 3.8 on fixed cylinders.** Each type outside A admits a Weyl map
on its fixed cylinder which is exactly the restriction of a single ambient
extension. The local condition R holds for these restrictions with n equal
to the number of ambient zero orbits of that type outside the prescription. -/
theorem lemma_3_8_cylinder_fixedModels (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hf : ∀ (g : G) (x y : cylinderDataSet A), y.val = g • x.val → f y = g • f x)
    (h0 : ∀ g : G, g • (0 : Y) = 0) (hs : HasFixedCylinderSteps f R) :
    ∃ F : C(X × I, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) ∧
      (∀ p : cylinderDataSet A, F p = f p) ∧ (F ⁻¹' {0} \ cylinderDataSet A).Finite ∧
      ∀ T ∈ orbitTypeOf G '' Aᶜ,
        ∃ (K : Subgroup G) (u : C(↥(fixedSubMulAction K X) × I, fixedSubMulAction K Y)),
          OrbitType.mk K = T ∧ (∀ (q : WeylGroup K) x t, u (q • x, t) = q • u (x, t)) ∧
          (∀ x t, F (x.val, t) = (u (x, t) : Y)) ∧
          R K u (traceOrbitsOfType (cylinderDataSet A) T (F ⁻¹' {0})).ncard := by
  have : ContinuousConstSMul G (X × I) :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  have hz : ∀ g : G, ∀ y ∈ ({0} : Set Y), g • y ∈ ({0} : Set Y) := by
    rintro g _ rfl
    exact h0 g
  obtain ⟨F, hF, hpres, hfin, hmodel⟩ := lemma_3_8_of_typeModelSteps
    (isClosed_cylinderDataSet ha) (cylinderDataSet_invariant hi) f hf hz hs.typeModelSteps
  rw [cylinder_orbitTypes] at hmodel
  refine ⟨F, fun g x t => hF g (x, t), hpres, hfin, fun T hT => ?_⟩
  obtain ⟨K, v, he, hv, hu, -, hr⟩ := hmodel T hT
  let e := fixedCylinderHomeomorph K X
  refine ⟨K, v.comp ⟨_, e.symm.continuous⟩, he, ?_, fun x t => hu (e.symm (x, t)), hr⟩
  intro q x t
  induction q using QuotientGroup.induction_on with | H g =>
  exact hv (g : WeylGroup K) (e.symm (x, t))

section Germs

open Filter Topology

/-- Conditions on a fixed cylinder. B is the prescribed target region,
for example a representation ball, and M lists admissible models for
germs at zeros of the indicated stabilizer. -/
def CylinderGermCondition (A : Set X) (B : Set Y) (allowed : Set (OrbitType G))
    (M : ∀ K : Subgroup G, ↥(fixedSubMulAction K X) × I → Set (↥(fixedSubMulAction K X) × I → Y))
    (K : Subgroup G) (u : C(↥(fixedSubMulAction K X) × I, fixedSubMulAction K Y)) (n : ℕ) :
    Prop :=
  (∀ p, (u p : Y) ∈ B) ∧ (0 < n → OrbitType.mk K ∈ allowed) ∧
  ∀ (y : fixedSubMulAction K X) t, (y : X) ∉ A → stabilizer G (y : X) = K →
    (u (y, t) : Y) = 0 → ∃ m ∈ M K (y, t), ∀ᶠ q in 𝓝 (y, t), (u q : Y) = m q

omit [Finite G] [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
/-- It suffices to check the local models at zeros over points outside
D. All points of exact stabilizer H in D lie in the original side A. -/
theorem cylinderGermCondition_of_outside_stage (hs : StratumStageFrom G A D)
    (hm : H ∈ stabilizer G '' Dᶜ) {B : Set Y} {allowed : Set (OrbitType G)}
    {M : ∀ K : Subgroup G, ↥(fixedSubMulAction K X) × I → Set (↥(fixedSubMulAction K X) × I → Y)}
    {u : C(↥(fixedSubMulAction H X) × I, fixedSubMulAction H Y)}
    (hb : ∀ p, (u p : Y) ∈ B)
    (hg : ∀ (y : fixedSubMulAction H X) t, (y : X) ∉ D → (u (y, t) : Y) = 0 →
      OrbitType.mk H ∈ allowed ∧ ∃ m ∈ M H (y, t), ∀ᶠ q in 𝓝 (y, t), (u q : Y) = m q) :
    CylinderGermCondition A B allowed M H u (fixedCylinderZeroOrbits D u).ncard := by
  refine ⟨hb, fun hn => ?_, fun y t hy he hz => ?_⟩
  · obtain ⟨_, ⟨y, t⟩, ⟨hy, hz⟩, _⟩ := nonempty_of_ncard_ne_zero hn.ne'
    exact (hg y t (fun h => hy (Or.inl h)) hz).1
  · have hn : (y : X) ∉ D := fun h =>
      hs.not_mem_of_stabilizer hm ⟨h, hy⟩ (congrArg OrbitType.mk he)
    exact (hg y t hn hz).2

private theorem fixed_rep_of_type {G X : Type*} [Group G] [MulAction G X] {K : Subgroup G}
    {x : X} (he : OrbitType.mk K = orbitTypeOf G x) :
    ∃ (a : G) (y : fixedSubMulAction K X), (y : X) = a • x ∧ stabilizer G (y : X) = K := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.mp he.symm
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at ha
  exact ⟨a, ⟨a • x, fun k hk => mem_stabilizer_iff.mp (ha.symm ▸ hk)⟩, rfl, ha⟩

/-- **Conditional step for Lemma 3.8, prescribed ends and fixed-cylinder germs.** Under the
relative Weyl extension hypothesis the fixed-cylinder models determine
translated germs at every zero. All zeros lie in the interior off the side
and have permitted types. -/
theorem lemma_3_8_cylinder_zeroGerms (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (h0 : ∀ g : G, g • (0 : Y) = 0)
    {B : Set Y} (hb : ∀ g : G, ∀ y ∈ B, g • y ∈ B)
    (allowed : Set (OrbitType G))
    (M : ∀ K : Subgroup G, ↥(fixedSubMulAction K X) × I → Set (↥(fixedSubMulAction K X) × I → Y))
    (φ ψ : C(X, Y)) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x)
    (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
    (hφb : ∀ x, φ x ∈ B \ {0}) (hψb : ∀ x, ψ x ∈ B \ {0})
    (v : C(A × I, Y))
    (hv : ∀ (g : G) (a : A) t, v (⟨g • a.val, hi g a a.2⟩, t) = g • v (a, t))
    (hv₀ : ∀ a : A, v (a, 0) = φ a) (hv₁ : ∀ a : A, v (a, 1) = ψ a)
    (hvb : ∀ p, v p ∈ B \ {0})
    (hs : ∀ f : C(cylinderDataSet A, Y),
      (∀ (g : G) (p : cylinderDataSet A),
        f ⟨(g • p.val.1, p.val.2), cylinderDataSet_invariant hi g p p.2⟩ = g • f p) →
      (∀ x : X, f ⟨(x, 0), Or.inr (Or.inl rfl)⟩ = φ x) →
      (∀ x : X, f ⟨(x, 1), Or.inr (Or.inr rfl)⟩ = ψ x) →
      (∀ (a : A) t, f ⟨(a.val, t), Or.inl a.2⟩ = v (a, t)) →
      HasFixedCylinderSteps f (CylinderGermCondition A B allowed M)) :
    ∃ F : C(X × I, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) ∧
      (∀ x, F (x, 0) = φ x) ∧ (∀ x, F (x, 1) = ψ x) ∧
      (∀ (a : A) t, F (a.val, t) = v (a, t)) ∧ (∀ p, F p ∈ B) ∧
      (F ⁻¹' {0}).Finite ∧ Disjoint (F ⁻¹' {0}) (cylinderDataSet A) ∧
      ∀ x t, F (x, t) = 0 → orbitTypeOf G x ∈ allowed ∧
        ∃ (K : Subgroup G) (y : fixedSubMulAction K X) (g : G),
          stabilizer G (y : X) = K ∧ g • (y : X) = x ∧
          ∃ m ∈ M K (y, t), ∀ᶠ q : ↥(fixedSubMulAction K X) × I in 𝓝 (y, t),
            F (g • q.1.val, q.2) = g • m q := by
  obtain ⟨f, hf, hf₀, hf₁, hfv⟩ := exists_cylinder_data ha hi φ ψ hφ hψ v hv hv₀ hv₁
  have he (g : G) (p q : cylinderDataSet A) (hq : q.val = g • p.val) :
      f q = g • f p := (congrArg f (Subtype.ext hq)).trans (hf g p)
  obtain ⟨F, hF, hpres, hfin, hmodel⟩ :=
    lemma_3_8_cylinder_fixedModels ha hi he h0 (hs f hf hf₀ hf₁ hfv)
  have h₀ (x : X) : F (x, 0) = φ x :=
    (hpres ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (hf₀ x)
  have h₁ (x : X) : F (x, 1) = ψ x :=
    (hpres ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (hf₁ x)
  have hside (a : A) (t : I) : F (a.val, t) = v (a, t) :=
    (hpres ⟨(a.val, t), Or.inl a.2⟩).trans (hfv a t)
  have hdata (p : X × I) (hp : p ∈ cylinderDataSet A) : F p ∈ B \ {0} := by
    rcases p with ⟨x, t⟩
    change x ∈ A ∨ t = 0 ∨ t = 1 at hp
    rcases hp with h | rfl | rfl
    · exact (hside ⟨x, h⟩ t).symm ▸ hvb _
    · exact (h₀ x).symm ▸ hφb x
    · exact (h₁ x).symm ▸ hψb x
  have hd : Disjoint (F ⁻¹' {0}) (cylinderDataSet A) :=
    disjoint_left.mpr fun _ hx ha => (hdata _ ha).2 hx
  have hfin' : (F ⁻¹' {0}).Finite :=
    hfin.subset fun _ hx => ⟨hx, disjoint_left.mp hd hx⟩
  refine ⟨F, hF, h₀, h₁, hside, ?_, hfin', hd, ?_⟩
  · rintro ⟨x, t⟩
    by_cases hx : x ∈ A
    · exact (hdata _ (Or.inl hx)).1
    obtain ⟨K, u, heq, -, hu, hB, -⟩ := hmodel _ ⟨x, hx, rfl⟩
    obtain ⟨a, y, hxy, -⟩ := fixed_rep_of_type heq
    have hy : F (a • x, t) ∈ B := by rw [← hxy, hu]; exact hB _
    simpa only [hF, inv_smul_smul] using hb a⁻¹ _ hy
  intro x t hxt
  have hp : (x, t) ∉ cylinderDataSet A :=
    disjoint_left.mp hd (show (x, t) ∈ F ⁻¹' {0} from hxt)
  have hx : x ∉ A := fun h => hp (Or.inl h)
  obtain ⟨K, u, heq, -, hu, -, hc, hm⟩ := hmodel _ ⟨x, hx, rfl⟩
  have hft : (traceOfType (cylinderDataSet A) (orbitTypeOf G x) (F ⁻¹' {0})).Finite :=
    hfin'.subset fun _ h => h.1
  have hv' : (x, t) ∈ traceOfType (cylinderDataSet A) (orbitTypeOf G x) (F ⁻¹' {0}) :=
    ⟨hxt, hp, congrArg OrbitType.mk (stabilizer_homotopyAction G (x, t))⟩
  have hpos := (ncard_pos (hft.image (Quotient.mk (orbitRel G (X × I))))).mpr
    ⟨_, mem_image_of_mem _ hv'⟩
  obtain ⟨a, y, hxy, ha⟩ := fixed_rep_of_type heq
  have hn : (y : X) ∉ A := fun h => hx (by simpa [hxy] using hi a⁻¹ _ h)
  have hy : (u (y, t) : Y) = 0 := by rw [← hu, hxy, hF, hxt, h0]
  obtain ⟨m, hm', hg⟩ := hm y t hn ha hy
  refine ⟨heq ▸ hc hpos, K, y, a⁻¹, ha, by rw [hxy, inv_smul_smul], m, hm', ?_⟩
  filter_upwards [hg] with q hq
  rw [hF, hu, hq]

end Germs

end KushkuleyBalanov
