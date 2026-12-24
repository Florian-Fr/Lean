module

public import TopComb.Cohomology.BorelDimension.SphereGysin

/-!
# Relative Euler classes and localization

Let `f : Y → X` be an equivariant map of `G`-spaces whose cone pairs have Thom classes
`t_Y ∈ H^r_G(CY, Y)` and `t_X ∈ H^d_G(CX, X)`. If `r ≤ d` then `f^* t_X = c ⌣ t_Y` for one class
`c ∈ H^{d-r}(BG)`, the **relative Euler class** of `f`; for `Y = ∅` it is the Euler class of `X` up
to a unit.

If the restriction `H^*_G(X) → H^*_G(Y)` is an isomorphism after localization at a multiplicative
set `S`, then for some `s ∈ S` the class `s ⌣ t_Y` lies in the image of `H^*_G(CX, X)`. Hence the
relative Euler class divides `s`. No stationary points are assumed.

* `TopComb.BorelDimension.act`: the action of `H^*(BG)` on `H^*_G(CX, X)`;
* `TopComb.BorelDimension.exists_lift_of_isBorelLocalIso`: the localization argument;
* `TopComb.BorelDimension.IsRelEuler`, `TopComb.BorelDimension.IsRelEuler.comp`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology

namespace TopComb.BorelDimension

variable {G : Type} [Group G] {X Y W : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [TopologicalSpace W] [MulAction G W] [ContinuousConstSMul G W]
  {k : Type} [Field k]

local notation "kk" => ModuleCat.of k k

variable (G k) in
/-- The cohomology group `H^n(BG; k)`. -/
abbrev Base (n : ℕ) : ModuleCat k := (of (classifyingSpace G)).singularCohomology kk k kk n

variable (G X k) in
/-- The group `H^n_G(CX, X; k)`. -/
abbrev Rel (n : ℕ) : ModuleCat k := (conePairBorel G X).singularCohomology kk k kk n

/-- The cup product of `H^*(BG; k)`. -/
abbrev mul {q r m : ℕ} (h : q + r = m) (a : Base G k q) (b : Base G k r) : Base G k m :=
  (of (classifyingSpace G)).singularCup k (λ_ kk).inv (λ_ kk).hom q r m h a b

/-- The action `a ⌣ w` of `a ∈ H^q(BG; k)` on `w ∈ H^r_G(CX, X; k)`. -/
def act {q r m : ℕ} (h : q + r = m) (a : Base G k q) : Rel G X k r →ₗ[k] Rel G X k m :=
  ((conePairBorel G X).pullbackCup kk (borelProjHom G (Cone X)) r q m h).flip a

theorem act_eq {q r m : ℕ} (h : q + r = m) (a : Base G k q) (w : Rel G X k r) :
    act h a w = (conePairBorel G X).pullbackCup kk (borelProjHom G (Cone X)) r q m h w a := rfl

theorem act_act {p q r n s m : ℕ} (h₁ : p + s = m) (h₂ : q + r = s) (h₃ : n + r = m)
    (h₄ : p + q = n) (a : Base G k p) (b : Base G k q) (w : Rel G X k r) :
    act h₁ a (act h₂ b w) = act h₃ (mul h₄ a b) w := by
  rw [act_eq, act_eq, act_eq]
  refine (TopPair.pullbackCup_pullbackCup (M := kk) _ _ h₄ h₂ h₁ h₃ w b a).trans ?_
  rw [rightUnitor_eq]
  rfl

theorem act_add {q r m : ℕ} (h : q + r = m) (a b : Base G k q) (w : Rel G X k r) :
    act h (a + b) w = act h a w + act h b w :=
  map_add ((conePairBorel G X).pullbackCup kk (borelProjHom G (Cone X)) r q m h w) a b

theorem act_zero {q r m : ℕ} (h : q + r = m) (w : Rel G X k r) :
    act h (0 : Base G k q) w = 0 :=
  map_zero ((conePairBorel G X).pullbackCup kk (borelProjHom G (Cone X)) r q m h w)

theorem map_act (f : EquivariantMap G Y X) {q r m : ℕ} (h : q + r = m) (a : Base G k q)
    (w : Rel G X k r) : TopPair.singularCohomologyMap (conePairMap f) m (act h a w) =
      act h a (TopPair.singularCohomologyMap (conePairMap f) r w) :=
  conePairMap_pullbackCup f h w a

theorem euler_act {q r m : ℕ} (h : q + r = m) (a : Base G k q) (w : Rel G X k r) :
    euler (act h a w) = mul h a (euler w) :=
  (congrArg (TopCat.singularCohomologyMap (apexSection G X) m)
    (relToAbs_pullbackCup w q m h a)).trans (map_apexSection_proj kk m _)

/-- The image of `w` in `H^r_G(CX)` comes from its Euler class. -/
theorem map_proj_euler {r : ℕ} (w : Rel G X k r) :
    TopCat.singularCohomologyMap (borelProjHom G (Cone X)) r (euler w) =
      (conePairBorel G X).singularCohomologyπ kk k kk r w :=
  map_proj_apexSection kk r _

theorem coneMap_proj (f : EquivariantMap G Y X) :
    TopPair.Hom.fst (conePairMap f) ≫ borelProjHom G (Cone X) = borelProjHom G (Cone Y) :=
  TopCat.ext fun z ↦ by
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    exact ((congrArg (borelBaseProj G (Cone X)) (borelMap_mk (coneMap f) e w)).trans
      (borelBaseProj_mk _ _)).trans (borelBaseProj_mk _ _).symm

theorem euler_map (f : EquivariantMap G Y X) {r : ℕ} (w : Rel G X k r) :
    euler (TopPair.singularCohomologyMap (conePairMap f) r w) = euler w := by
  have h1 : (conePairBorel G Y).singularCohomologyπ kk k kk r
      (TopPair.singularCohomologyMap (conePairMap f) r w) =
      TopCat.singularCohomologyMap (borelProjHom G (Cone Y)) r (euler w) := by
    refine (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := kk) (k := k)
      (M := kk) (conePairMap f) r) w).symm.trans ?_
    refine (congrArg _ (map_proj_euler w)).symm.trans ?_
    exact (map_comp_apply _ _ r _).symm.trans (congrArg
      (fun g ↦ TopCat.singularCohomologyMap g r (euler w)) (coneMap_proj f))
  exact (congrArg (TopCat.singularCohomologyMap (apexSection G Y) r) h1).trans
    (map_apexSection_proj kk r _)

theorem euler_sub {r : ℕ} (v w : Rel G X k r) : euler (v - w) = euler v - euler w := by
  have h : euler (v - w) = TopCat.singularCohomologyMap (apexSection G X) r
    ((conePairBorel G X).singularCohomologyπ kk k kk r v -
      (conePairBorel G X).singularCohomologyπ kk k kk r w) := congrArg _ (map_sub _ _ _)
  exact h.trans (map_sub _ _ _)

/-- A class of `BG` vanishes in `H^*_G(X)` if and only if it is the Euler class of some class of
`(CX, X)`. -/
theorem pullback_eq_zero_iff {r : ℕ} (a : Base G k r) :
    borelBaseCohomologyPullback G X kk k kk r a = 0 ↔ ∃ w : Rel G X k r, euler w = a := by
  have hex := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((conePairBorel G X).singularCohomology_exact_space kk k kk r))
      (TopCat.singularCohomologyMap (borelProjHom G (Cone X)) r a)
  have h0 : TopCat.singularCohomologyMap (conePairBorel G X).map r
      (TopCat.singularCohomologyMap (borelProjHom G (Cone X)) r a) = 0 ↔
      borelBaseCohomologyPullback G X kk k kk r a = 0 := by
    rw [restrict_proj]
    exact map_eq_zero_iff (borelCohomologyMap (joinLeftFst G X PUnit.{1}) r).hom
      (bijective_joinLeftFst r).1
  refine h0.symm.trans (hex.trans (exists_congr fun w ↦ ⟨fun h ↦ ?_, ?_⟩))
  · exact (congrArg (TopCat.singularCohomologyMap (apexSection G X) r) h).trans
      (map_apexSection_proj kk r a)
  · rintro rfl
    exact (map_proj_euler w).symm

/-- A class of `(CX, X)` of positive degree with zero Euler class is in the image of the connecting
map. -/
theorem exists_connecting_of_euler {n : ℕ} {w : Rel G X k (n + 1)} (h : euler w = 0) :
    ∃ x, connecting G X k n x = w :=
  exists_connecting_eq ((euler_eq_zero_iff w).1 h)

theorem eq_zero_of_euler {w : Rel G X k 0} (h : euler w = 0) : w = 0 := by
  have hi : Function.Injective ((conePairBorel G X).singularCohomologyπ kk k kk 0) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact hi (((euler_eq_zero_iff w).1 h).trans (map_zero _).symm)

/-- **Localization of the cone pair.** If `H^*_G(X) → H^*_G(Y)` is an isomorphism after localization
at the multiplicative set `S`, then every class `t` of `(CY, Y)` becomes the image of a class of
`(CX, X)` after multiplication by an element of `S`. -/
theorem exists_lift_of_isBorelLocalIso {S : Set (BorelClass G k)} (hS : IsMultiplicative S)
    {f : EquivariantMap G Y X} (hf : IsBorelLocalIso kk S f) {r : ℕ} (t : Rel G Y k r) :
    ∃ s ∈ S, ∃ (m : ℕ) (h : s.1 + r = m) (w : Rel G X k m),
      TopPair.singularCohomologyMap (conePairMap f) m w = act h s.2 t := by
  have h0 : borelCohomologyMap f r (borelBaseCohomologyPullback G X kk k kk r (euler t)) = 0 := by
    have h := (pullback_eq_zero_iff (X := Y) (euler t)).2 ⟨t, rfl⟩
    exact (ConcreteCategory.congr_hom (borelBaseCohomologyPullback_comp_borelCohomologyMap
      (R := kk) (k := k) (M := kk) f r) (euler t)).trans h
  obtain ⟨s, hs, hsz⟩ := hf.1 r _ h0
  have h1 : borelBaseCohomologyPullback G X kk k kk (s.1 + r) (mul rfl s.2 (euler t)) = 0 := by
    refine Eq.trans ?_ hsz
    rw [borelCupAction_apply]
    exact (TopCat.singularCup_naturality ..).symm
  obtain ⟨w, hw⟩ := (pullback_eq_zero_iff _).1 h1
  obtain ⟨m, hm⟩ : ∃ m, s.1 + r = m := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Rel G X k m, euler w = mul hm s.2 (euler t) := by
    subst hm
    exact ⟨w, hw⟩
  have hv : euler (TopPair.singularCohomologyMap (conePairMap f) m w - act hm s.2 t) = 0 := by
    rw [euler_sub, euler_map, euler_act, hw, sub_self]
  cases m with
  | zero => exact ⟨s, hs, 0, hm, w, sub_eq_zero.1 (eq_zero_of_euler hv)⟩
  | succ n =>
    obtain ⟨y, hy⟩ := exists_connecting_of_euler hv
    obtain ⟨s', hs', x, hx⟩ := hf.2 n y
    have h2 := connecting_borelCupAction (X := Y) (rfl : s'.1 + n = _) rfl s'.2 y
    refine ⟨⟨s'.1 + s.1, mul rfl s'.2 s.2⟩, hS.mul_mem s' hs' s hs _ rfl, s'.1 + n + 1,
      by simp only; omega, act rfl s'.2 w - ((-1 : ℤ) ^ s'.1) • connecting G X k (s'.1 + n) x, ?_⟩
    rw [map_sub, map_act, map_zsmul, conePairMap_connecting, hx, h2, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
    have h3 : (conePairBorel G Y).pullbackCup kk (borelProjHom G (Cone Y)) (n + 1) s'.1
        (s'.1 + n + 1) rfl (connecting G Y k n y) s'.2 = act rfl s'.2 (connecting G Y k n y) := rfl
    rw [h3, hy, map_sub, sub_sub_cancel]
    exact act_act _ _ _ _ _ _ _

/-! ### Relative Euler classes -/

/-- The class `c ∈ H^*(BG; k)` is the **relative Euler class** of the equivariant map `f : Y → X`
for the Thom classes `u` of `(CY, Y)` and `t` of `(CX, X)` if `f^* t = c ⌣ u`. -/
def IsRelEuler (f : EquivariantMap G Y X) {r d : ℕ} (u : Rel G Y k r) (t : Rel G X k d)
    (c : BorelClass G k) : Prop :=
  ∃ h : c.1 + r = d, TopPair.singularCohomologyMap (conePairMap f) d t = act h c.2 u

theorem exists_isRelEuler (f : EquivariantMap G Y X) {r d : ℕ} {u : Rel G Y k r}
    (hu : IsThomClass (coneBase G Y) u) (t : Rel G X k d) (h : r ≤ d) :
    ∃ c, IsRelEuler f u t c := by
  obtain ⟨q, hq⟩ : ∃ q, q + r = d := ⟨d - r, by omega⟩
  obtain ⟨c, hc⟩ := (hu.bijective q d hq).2 (TopPair.singularCohomologyMap (conePairMap f) d t)
  exact ⟨⟨q, c⟩, hq, hc.symm⟩

theorem act_injective {r : ℕ} {u : Rel G Y k r} (hu : IsThomClass (coneBase G Y) u) {q m : ℕ}
    (h : q + r = m) {a b : Base G k q} (hab : act h a u = act h b u) : a = b :=
  (hu.bijective q m h).1 hab

theorem conePairMap_comp (f : EquivariantMap G W X) (g : EquivariantMap G Y W) :
    conePairMap (f.comp g) = conePairMap g ≫ conePairMap f :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ by
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    exact (borelMap_mk (coneMap (f.comp g)) e w).trans (((congrArg (borelMap (coneMap f))
      (borelMap_mk (coneMap g) e w))).trans (borelMap_mk (coneMap f) e (coneMap g w))).symm)

/-- **Relative Euler classes are multiplicative.** -/
theorem IsRelEuler.comp {f : EquivariantMap G W X} {g : EquivariantMap G Y W} {r s d : ℕ}
    {u : Rel G Y k r} (hu : IsThomClass (coneBase G Y) u) {v : Rel G W k s} {t : Rel G X k d}
    {a b c : BorelClass G k}
    (hf : IsRelEuler f v t a) (hg : IsRelEuler g u v b) (hc : IsRelEuler (f.comp g) u t c)
    (h : a.1 + b.1 = c.1) : c.2 = mul h a.2 b.2 := by
  obtain ⟨h₁, hf⟩ := hf
  obtain ⟨h₂, hg⟩ := hg
  obtain ⟨h₃, hc⟩ := hc
  refine act_injective hu h₃ ?_
  rw [← hc, conePairMap_comp, TopPair.singularCohomologyMap_comp_apply, hf, map_act, hg]
  exact act_act _ _ _ _ _ _ _

/-- If `s ⌣ u` is the image of a class of `(CX, X)`, then `s` is zero or a multiple of the relative
Euler class. -/
theorem IsRelEuler.exists_eq_mul {f : EquivariantMap G Y X} {r d : ℕ} {u : Rel G Y k r}
    (hu : IsThomClass (coneBase G Y) u) {t : Rel G X k d} (ht : IsThomClass (coneBase G X) t)
    {c : BorelClass G k} (hc : IsRelEuler f u t c) {q m : ℕ} (h : q + r = m) {s : Base G k q}
    {w : Rel G X k m} (hw : TopPair.singularCohomologyMap (conePairMap f) m w = act h s u) :
    s = 0 ∨ ∃ (n : ℕ) (hn : n + c.1 = q) (a : Base G k n), s = mul hn a c.2 := by
  obtain ⟨h₁, hc⟩ := hc
  rcases lt_or_ge m d with hm | hm
  · have := ht.vanish m hm
    refine .inl (act_injective hu h ?_)
    rw [← hw, Subsingleton.elim w 0, map_zero, act_zero]
  · obtain ⟨n, hn⟩ : ∃ n, n + d = m := ⟨m - d, by omega⟩
    obtain ⟨a, rfl⟩ := (ht.bijective n m hn).2 w
    have hn' : n + c.1 = q := by omega
    refine .inr ⟨n, hn', a, act_injective hu h ?_⟩
    rw [← hw]
    refine (map_act f hn a t).trans ?_
    rw [hc]
    exact act_act _ _ _ _ _ _ _

/-- If `s ⌣ u` is the image of a class of `(CX, X)` for some `s ≠ 0`, then the degrees satisfy
`r ≤ d`. -/
theorem le_of_lift {f : EquivariantMap G Y X} {r d : ℕ} {u : Rel G Y k r}
    (hu : IsThomClass (coneBase G Y) u) {t : Rel G X k d} (ht : IsThomClass (coneBase G X) t)
    {q m : ℕ} (h : q + r = m) {s : Base G k q} (hs : s ≠ 0) {w : Rel G X k m}
    (hw : TopPair.singularCohomologyMap (conePairMap f) m w = act h s u) : r ≤ d := by
  by_contra! hr
  refine hs (act_injective hu h ?_)
  rcases lt_or_ge m d with hm | hm
  · have := ht.vanish m hm
    rw [← hw, Subsingleton.elim w 0, map_zero, act_zero]
  · obtain ⟨n, hn⟩ : ∃ n, n + d = m := ⟨m - d, by omega⟩
    obtain ⟨a, rfl⟩ := (ht.bijective n m hn).2 w
    have := hu.vanish d hr
    rw [← hw, act_zero]
    refine (map_act f hn a t).trans ?_
    rw [Subsingleton.elim (TopPair.singularCohomologyMap (conePairMap f) d t) 0, map_zero]

end TopComb.BorelDimension
