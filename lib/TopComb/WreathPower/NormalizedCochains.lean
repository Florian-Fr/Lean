module

public import TopComb.WreathPower.Normalization

@[expose] public section

/-!
# Normalized cochains of the standard simplices

The cochains of the standard simplices that vanish on the cells that are not injective form the
simplicial modules `WreathPower.normCochains F k`, and `WreathPower.normCocycles F k` are the
cocycles among them. Every simplicial module over a field is made of these, see
`TopComb.WreathPower.Decomposition`.

* `WreathPower.exactAt_hom_normCochains`: the cohomology of the linear operations on the normalized
  cochains with values in a cosimplicial module `M` vanishes.
* `WreathPower.concentrated_hom_normCocycles`, `WreathPower.concentrated_multi_normCocycles`: the
  cohomology of the linear, or multilinear, operations on normalized cocycles is concentrated in
  one degree and at most one-dimensional if this holds for the one of `M`.
* `WreathPower.JointlyInjective.hom_normCocycles`: if a class of `M` is zero as soon as its images
  in the cosimplicial modules `N i` are zero, then this holds also for the linear operations on
  normalized cocycles.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower

/-! ### Pullback and pushforward of operations -/

section Functoriality

variable {F : Type} [CommRing F] {U V W : SimplicialModule F} {M N : CosimplicialModule F}

/-- The composite of natural maps of simplicial modules. -/
def homComp (t : SimplicialModule.Hom V W) (s : SimplicialModule.Hom U V) :
    SimplicialModule.Hom U W where
  app m := t.app m ∘ₗ s.app m
  naturality f x := by
    rw [LinearMap.comp_apply, s.naturality, t.naturality]
    rfl

/-- **The pullback of linear operations** along a natural map. -/
def homPull (s : SimplicialModule.Hom W V) (M : CosimplicialModule F) :
    CosimplicialModule.Hom (hom V M) (hom W M) where
  app m := LinearMap.lcomp F (M.obj m) (s.app m)
  naturality f φ := LinearMap.ext fun x => by
    refine congrArg (M.map f) (congrArg (φ : V.obj _ →ₗ[F] M.obj _) ?_)
    exact (s.naturality f x).symm

theorem homPull_apply (s : SimplicialModule.Hom W V) {m : ℕ} (φ : V.obj m →ₗ[F] M.obj m) :
    (homPull s M).app m φ = φ ∘ₗ s.app m := rfl

/-- **The pushforward of linear operations** along a map of cosimplicial modules. -/
def homPush (V : SimplicialModule F) (f : CosimplicialModule.Hom M N) :
    CosimplicialModule.Hom (hom V M) (hom V N) where
  app m := LinearMap.compRight F (f.app m)
  naturality g _ := LinearMap.ext fun _ => f.naturality g _

theorem homPush_apply (f : CosimplicialModule.Hom M N) {m : ℕ} (φ : V.obj m →ₗ[F] M.obj m) :
    (homPush V f).app m φ = f.app m ∘ₗ φ := rfl

/-- **Families of maps that are jointly injective in cohomology.** -/
def JointlyInjective {I : Type*} {N : I → CosimplicialModule F}
    (f : ∀ i, CosimplicialModule.Hom M (N i)) : Prop :=
  ∀ (m : ℕ) (x : M.obj m), M.d m x = 0 → (∀ i, (f i).app m x ∈ (N i).cob m) → x ∈ M.cob m

end Functoriality

/-! ### Normalized cochains -/

section Normalized

variable (F : Type) [CommRing F]

variable {F} in
theorem not_injective_comp {k m n : ℕ} (f : Cell m n) {μ : Cell k m}
    (hμ : ¬ Function.Injective μ) : ¬ Function.Injective (f.comp μ) :=
  fun h => hμ fun _ _ hxy => h (congrArg f hxy)

/-- The cochains that vanish on the cells that are not injective. -/
def normCochainSubmodule (k m : ℕ) : Submodule F (Cell k m → F) where
  carrier := {c | ∀ μ : Cell k m, ¬ Function.Injective μ → c μ = 0}
  add_mem' {a b} ha hb μ hμ := by rw [Pi.add_apply, ha μ hμ, hb μ hμ, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r c hc μ hμ := by rw [Pi.smul_apply, hc μ hμ, smul_zero]

/-- The cocycles that vanish on the cells that are not injective. -/
def normCocycleSubmodule (k m : ℕ) : Submodule F (Cell k m → F) :=
  normCochainSubmodule F k m ⊓ LinearMap.ker (cochainD F k m)

/-- **The normalized cochains of the standard simplices.** -/
abbrev normCochains (k : ℕ) : SimplicialModule F where
  obj m := normCochainSubmodule F k m
  map f := ((cochains F k).map f).restrict fun _ hc _ hμ => hc _ (not_injective_comp f hμ)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- **The normalized cocycles of the standard simplices.** -/
abbrev normCocycles (k : ℕ) : SimplicialModule F where
  obj m := normCocycleSubmodule F k m
  map f := ((cochains F k).map f).restrict fun _ hc =>
    ⟨fun _ hμ => hc.1 _ (not_injective_comp f hμ), LinearMap.mem_ker.2 (by
      rw [cochainD_map, LinearMap.mem_ker.1 hc.2, map_zero])⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The free simplicial module on the cells of a standard simplex. -/
abbrev freeCells (m : ℕ) : SimplicialModule F where
  obj k := Cell k m →₀ F
  map f := Finsupp.lmapDomain F F fun μ => μ.comp f
  map_id _ := Finsupp.mapDomain_id
  map_comp f g _ := (Finsupp.mapDomain_comp (f := fun μ => OrderHom.comp μ f)
    (g := fun μ => OrderHom.comp μ g))

/-- The map of the free simplicial modules of a cell. -/
def freeCellsMap {m n : ℕ} (f : Cell m n) :
    SimplicialModule.Hom (freeCells F m) (freeCells F n) where
  app k := Finsupp.lmapDomain F F fun μ => f.comp μ
  naturality g x := by
    refine (Finsupp.mapDomain_comp (f := fun μ => OrderHom.comp μ g)
      (g := fun μ => OrderHom.comp f μ)).symm.trans ?_
    exact Finsupp.mapDomain_comp (f := fun μ => OrderHom.comp f μ)
      (g := fun μ => OrderHom.comp μ g)

variable {F}

theorem linearCombination_eq_zero {k m : ℕ} {c : Cell k m → F}
    (hc : ∀ μ : Cell k m, ¬ Function.Injective μ → c μ = 0) :
    ∀ {x : (freeCells F m).obj k}, x ∈ degenerate (freeCells F m) k →
      Finsupp.linearCombination F c x = 0 := by
  cases k with
  | zero => intro x hx; rw [(Submodule.mem_bot F).1 hx, map_zero]
  | succ k =>
    intro x hx
    refine LinearMap.mem_ker.1 (map_degen_mem
      (S := LinearMap.ker (Finsupp.linearCombination F c)) (fun i hi u => ?_) hx)
    refine LinearMap.mem_ker.2 ((Finsupp.linearCombination_mapDomain F
      (fun μ : Cell k m => μ.comp (degen k i)) u).trans ?_)
    refine (Finsupp.linearCombination_apply F u).trans (Finset.sum_eq_zero fun μ _ => ?_)
    exact (congrArg (u μ • ·) (hc _ (not_injective_comp μ (degen_not_injective k i hi)))).trans
      (smul_zero _)

variable (F) in
/-- The inclusion of the normalized cochains. -/
def normCochainsIncl (k : ℕ) : SimplicialModule.Hom (normCochains F k) (cochains F k) where
  app _ := Submodule.subtype _
  naturality _ _ := rfl

variable (F) in
/-- **The projection of the cochains to the normalized cochains.** -/
def normCochainsProj (k : ℕ) : SimplicialModule.Hom (cochains F k) (normCochains F k) where
  app m :=
    { toFun := fun c => ⟨fun μ => Finsupp.linearCombination F c
        (normalize (freeCells F m) k (Finsupp.single μ 1)), fun μ hμ => by
          have h : (Finsupp.single μ 1 : (freeCells F m).obj k) ∈ degenerate (freeCells F m) k := by
            have := map_mem_degenerate (V := freeCells F m) hμ (Finsupp.single OrderHom.id 1)
            rwa [show (freeCells F m).map μ (Finsupp.single OrderHom.id 1) =
              Finsupp.single μ 1 from Finsupp.mapDomain_single] at this
          exact (congrArg _ (normalize_of_mem_degenerate h)).trans (map_zero _)⟩
      map_add' := fun c c' => Subtype.ext (funext fun μ => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
          sum_add_distrib, Submodule.coe_add])
      map_smul' := fun r c => Subtype.ext (funext fun μ => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, smul_eq_mul,
          mul_left_comm _ r, ← mul_sum, Submodule.coe_smul, RingHom.id_apply]) }
  naturality {m n} f c := Subtype.ext (funext fun μ => by
    refine (Finsupp.linearCombination_mapDomain F (v' := c) (fun ν : Cell k m => f.comp ν)
      (normalize (freeCells F m) k (Finsupp.single μ 1))).symm.trans ?_
    refine congrArg (Finsupp.linearCombination F c)
      ((hom_normalize (freeCellsMap F f) (Finsupp.single μ 1)).trans ?_)
    exact congrArg (normalize (freeCells F n) k) Finsupp.mapDomain_single)

theorem normCochainsProj_incl {k m : ℕ} (c : (normCochains F k).obj m) :
    (normCochainsProj F k).app m c.1 = c := Subtype.ext (funext fun μ => by
  have h := linearCombination_eq_zero c.2
    (sub_normalize_mem (V := freeCells F m) (Finsupp.single μ 1))
  rw [map_sub, sub_eq_zero] at h
  exact h.symm.trans ((Finsupp.linearCombination_single F 1 μ).trans (one_smul F _)))

/-- **The operations on the normalized cochains are acyclic**, in every degree. -/
theorem exactAt_hom_normCochains (k : ℕ) (M : CosimplicialModule F) (m : ℕ) :
    (hom (normCochains F k) M).ExactAt m :=
  CosimplicialModule.ExactAt.of_iso (homPull (normCochainsIncl F k) M)
    (homPull (normCochainsProj F k) M)
    (fun m φ => LinearMap.ext fun c =>
      congrArg (φ : (normCochains F k).obj m →ₗ[F] M.obj m) (normCochainsProj_incl c))
    (exactAt_hom_cochains k M m)

/-- **The multilinear operations on the normalized cochains are acyclic.** -/
theorem exactAt_multi_normCochains {ι : Type} [Fintype ι] [Nonempty ι] (k : ℕ)
    (M : CosimplicialModule F) (m : ℕ) : (multi (normCochains F k) M ι).ExactAt m :=
  CosimplicialModule.ExactAt.of_iso (pull (normCochainsIncl F k) M ι)
    (pull (normCochainsProj F k) M ι)
    (fun m φ => MultilinearMap.ext fun c =>
      congrArg (φ : MultilinearMap (RingHom.id F) (fun _ : ι => (normCochains F k).obj m) (M.obj m))
        (funext fun i => normCochainsProj_incl (c i)))
    (exactAt_multi_cochains k M m)

/-! ### The exact sequences -/

variable (F) in
/-- The inclusion of the normalized cocycles in the normalized cochains. -/
def normCocyclesIncl (k : ℕ) : SimplicialModule.Hom (normCocycles F k) (normCochains F k) where
  app _ := Submodule.inclusion fun _ hc => hc.1
  naturality _ _ := rfl

theorem not_injective_face {k m : ℕ} {μ : Cell (k + 1) m} (hμ : ¬ Function.Injective μ)
    {c : Cell k m → F} (hc : ∀ ν : Cell k m, ¬ Function.Injective ν → c ν = 0) :
    cochainD F k m c μ = 0 := by
  let χ : (freeCells F m).obj k →ₗ[F] F := Finsupp.linearCombination F c
  have h := sum_face_mem_degenerate (V := freeCells F m) (map_mem_degenerate (V := freeCells F m) hμ
    (Finsupp.single OrderHom.id 1))
  have h' := linearCombination_eq_zero hc h
  rw [map_sum] at h'
  refine (cochainD_apply c μ).trans (Eq.trans (sum_congr rfl fun j _ => ?_) h')
  have e : (freeCells F m).map (face k j) ((freeCells F m).map μ (Finsupp.single OrderHom.id 1)) =
      Finsupp.single (μ.comp (face k j)) 1 := by
    refine (congrArg (Finsupp.mapDomain _) Finsupp.mapDomain_single).trans ?_
    exact Finsupp.mapDomain_single
  rw [map_smul, e]
  exact congrArg ((-1 : F) ^ j * ·) ((Finsupp.linearCombination_single F 1 _).trans
    (one_smul F _)).symm

variable (F) in
/-- The coboundary from the normalized cochains to the normalized cocycles. -/
def normCoboundary (k : ℕ) : SimplicialModule.Hom (normCochains F k) (normCocycles F (k + 1)) where
  app m := ((cochainD F k m).comp (Submodule.subtype _)).codRestrict _ fun c =>
    ⟨fun _ hμ => not_injective_face hμ c.2, LinearMap.mem_ker.2 (cochainD_cochainD c.1)⟩
  naturality _ _ := rfl

theorem normCoboundary_surjective (k m : ℕ) :
    Function.Surjective ((normCoboundary F k).app m) := by
  intro c
  obtain ⟨b, hb⟩ : ∃ b, b = fun μ : Cell k m => c.1 (cone μ) := ⟨_, rfl⟩
  have hn : ∀ μ : Cell k m, ¬ Function.Injective μ → b μ = 0 := fun μ hμ => by
    rw [hb]
    refine c.2.1 _ fun h => hμ ?_
    rw [← cone_zero μ]
    intro x y hxy
    have := congrArg Fin.val (h (a₁ := face k 0 x) (a₂ := face k 0 y) hxy)
    simp only [face_val] at this
    exact Fin.ext (by split_ifs at this <;> omega)
  refine ⟨⟨b, hn⟩, Subtype.ext (funext fun μ => ?_)⟩
  have h : ∑ j ∈ range (k + 3), (-1 : F) ^ j * c.1 ((cone μ).comp (face (k + 1) j)) = 0 :=
    congrFun (LinearMap.mem_ker.1 c.2.2) (cone μ)
  rw [sum_range_succ', pow_zero, one_mul, cone_zero] at h
  change cochainD F k m b μ = c.1 μ
  rw [cochainD_apply, ← sub_eq_zero, ← neg_eq_zero, neg_sub, sub_eq_neg_add, ← sum_neg_distrib]
  refine Eq.trans (congrArg (· + _) (sum_congr rfl fun j _ => ?_)) h
  rw [cone_succ, pow_succ, hb]
  ring

theorem normCoboundary_eq_zero_iff {k m : ℕ} (c : (normCochains F k).obj m) :
    (normCoboundary F k).app m c = 0 ↔ ∃ b, (normCocyclesIncl F k).app m b = c :=
  ⟨fun h => ⟨⟨c.1, c.2, LinearMap.mem_ker.2 (congrArg Subtype.val h)⟩, rfl⟩,
    fun ⟨b, hb⟩ => Subtype.ext ((congrArg (cochainD F k m) (congrArg Subtype.val hb)).symm.trans
      (LinearMap.mem_ker.1 b.2.2))⟩

end Normalized

/-! ### The shift of degree -/

section Shift

variable {F : Type} [Field F] {M : CosimplicialModule F}

/-- A cocycle `φ` of operations on normalized `(k + 1)`-cocycles extends: there is an operation `ψ`
on cochains with `δψ = φ ∘ δ`, and its restriction to the cocycles is a cocycle. -/
theorem exists_normExtension {k m : ℕ} (φ : (hom (normCocycles F (k + 1)) M).obj (m + 1))
    (hφ : (hom (normCocycles F (k + 1)) M).d (m + 1) φ = 0) :
    ∃ ψ : (hom (normCochains F k) M).obj m,
      (hom (normCochains F k) M).d m ψ = (homPull (normCoboundary F k) M).app (m + 1) φ ∧
      (hom (normCocycles F k) M).d m ((homPull (normCocyclesIncl F k) M).app m ψ) = 0 := by
  obtain ⟨ψ, hψ⟩ := (CosimplicialModule.mem_cob_succ _).1 (exactAt_hom_normCochains k M (m + 1)
    ((homPull (normCoboundary F k) M).app (m + 1) φ)
    (by rw [← CosimplicialModule.Hom.app_d, hφ, map_zero]))
  refine ⟨ψ, hψ, ?_⟩
  rw [← CosimplicialModule.Hom.app_d, hψ]
  refine LinearMap.ext fun c => ?_
  refine (congrArg (φ : (normCocycles F (k + 1)).obj (m + 1) →ₗ[F] M.obj (m + 1))
    ((normCoboundary_eq_zero_iff _).2 ⟨c, rfl⟩)).trans ?_
  exact map_zero (φ : (normCocycles F (k + 1)).obj (m + 1) →ₗ[F] M.obj (m + 1))

/-- **The shift of degree**: `φ` is a coboundary if and only if the restriction of `ψ` to the
cocycles is one. -/
theorem mem_cob_iff_normExtension {k m : ℕ} {φ : (hom (normCocycles F (k + 1)) M).obj (m + 1)}
    {ψ : (hom (normCochains F k) M).obj m}
    (h : (hom (normCochains F k) M).d m ψ = (homPull (normCoboundary F k) M).app (m + 1) φ) :
    φ ∈ (hom (normCocycles F (k + 1)) M).cob (m + 1) ↔
      (homPull (normCocyclesIncl F k) M).app m ψ ∈ (hom (normCocycles F k) M).cob m := by
  constructor
  · rintro ⟨χ, rfl⟩
    have h₁ : (hom (normCochains F k) M).d m
        (ψ - (homPull (normCoboundary F k) M).app m χ) = 0 := by
      rw [map_sub, h, CosimplicialModule.Hom.app_d, sub_self]
    have h₂ := (homPull (normCocyclesIncl F k) M).app_mem_cob (exactAt_hom_normCochains k M m _ h₁)
    rw [map_sub] at h₂
    have h₃ : (homPull (normCocyclesIncl F k) M).app m
        ((homPull (normCoboundary F k) M).app m χ) = 0 := by
      refine LinearMap.ext fun c => ?_
      refine (congrArg (χ : (normCocycles F (k + 1)).obj m →ₗ[F] M.obj m)
        ((normCoboundary_eq_zero_iff _).2 ⟨c, rfl⟩)).trans ?_
      exact map_zero (χ : (normCocycles F (k + 1)).obj m →ₗ[F] M.obj m)
    rwa [h₃, sub_zero] at h₂
  · intro hψ
    obtain ⟨ψ', h', h₀⟩ : ∃ ψ' : (hom (normCochains F k) M).obj m,
        (hom (normCochains F k) M).d m ψ' = (homPull (normCoboundary F k) M).app (m + 1) φ ∧
          (homPull (normCocyclesIncl F k) M).app m ψ' = 0 := by
      cases m with
      | zero => exact ⟨ψ, h, (CosimplicialModule.mem_cob_zero _).1 hψ⟩
      | succ m =>
        obtain ⟨χ, hχ⟩ := (CosimplicialModule.mem_cob_succ _).1 hψ
        have hinj : LinearMap.ker ((normCocyclesIncl F k).app m) = ⊥ :=
          LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext
            (congrArg (fun c : (normCochains F k).obj m => c.1) h)
        obtain ⟨r, hr⟩ := ((normCocyclesIncl F k).app m).exists_leftInverse_of_injective hinj
        let χ' : (hom (normCochains F k) M).obj m :=
          (χ : (normCocycles F k).obj m →ₗ[F] M.obj m) ∘ₗ r
        have hχ' : (homPull (normCocyclesIncl F k) M).app m χ' = χ := LinearMap.ext fun c =>
          congrArg (χ : (normCocycles F k).obj m →ₗ[F] M.obj m) (LinearMap.congr_fun hr c)
        refine ⟨ψ - (hom (normCochains F k) M).d m χ', ?_, ?_⟩
        · rw [map_sub, CosimplicialModule.d_d, sub_zero, h]
        · rw [map_sub, CosimplicialModule.Hom.app_d, hχ', hχ, sub_self]
    obtain ⟨κ, hκ⟩ := ((normCoboundary F k).app m).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (normCoboundary_surjective k m))
    let χ : (hom (normCocycles F (k + 1)) M).obj m :=
      (ψ' : (normCochains F k).obj m →ₗ[F] M.obj m) ∘ₗ κ
    have hχ : (homPull (normCoboundary F k) M).app m χ = ψ' := by
      refine LinearMap.ext fun b => ?_
      change (ψ' : (normCochains F k).obj m →ₗ[F] M.obj m) (κ ((normCoboundary F k).app m b)) =
        (ψ' : (normCochains F k).obj m →ₗ[F] M.obj m) b
      rw [← sub_eq_zero, ← map_sub]
      obtain ⟨a, ha⟩ := (normCoboundary_eq_zero_iff (κ ((normCoboundary F k).app m b) - b)).1 (by
        rw [map_sub, sub_eq_zero]
        exact LinearMap.congr_fun hκ _)
      rw [← ha]
      exact LinearMap.congr_fun h₀ a
    refine ⟨χ, LinearMap.ext fun c => ?_⟩
    obtain ⟨b, rfl⟩ := normCoboundary_surjective k (m + 1) c
    have h₁ : (homPull (normCoboundary F k) M).app (m + 1)
        ((hom (normCocycles F (k + 1)) M).d m χ) =
          (homPull (normCoboundary F k) M).app (m + 1) φ := by
      rw [CosimplicialModule.Hom.app_d, hχ, h']
    exact LinearMap.congr_fun h₁ b

/-- A cocycle of degree `0` of operations on normalized `(k + 1)`-cocycles is zero. -/
theorem exactAt_hom_normCocycles_zero (k : ℕ) (M : CosimplicialModule F) :
    (hom (normCocycles F (k + 1)) M).ExactAt 0 := by
  intro φ hφ
  have h := (CosimplicialModule.mem_cob_zero _).1 (exactAt_hom_normCochains k M 0
    ((homPull (normCoboundary F k) M).app 0 φ)
    (by rw [← CosimplicialModule.Hom.app_d, hφ, map_zero]))
  refine (CosimplicialModule.mem_cob_zero _).2 (LinearMap.ext fun c => ?_)
  obtain ⟨b, rfl⟩ := normCoboundary_surjective k 0 c
  exact LinearMap.congr_fun h b

theorem concentrated_hom_normCocycles_succ {k n : ℕ}
    (h : (hom (normCocycles F k) M).Concentrated n) :
    (hom (normCocycles F (k + 1)) M).Concentrated (n + 1) where
  exactAt m hm := by
    cases m with
    | zero => exact exactAt_hom_normCocycles_zero k M
    | succ m =>
      intro φ hφ
      obtain ⟨ψ, h₁, h₂⟩ := exists_normExtension φ hφ
      exact (mem_cob_iff_normExtension h₁).2 (h.exactAt m (fun e => hm (congrArg _ e)) _ h₂)
  dependent φ φ' hφ hφ' := by
    obtain ⟨ψ, h₁, h₂⟩ := exists_normExtension φ hφ
    obtain ⟨ψ', h₁', h₂'⟩ := exists_normExtension φ' hφ'
    obtain ⟨a, b, hab, hc⟩ := h.dependent _ _ h₂ h₂'
    refine ⟨a, b, hab, (mem_cob_iff_normExtension (ψ := a • ψ + b • ψ') ?_).2 ?_⟩
    · simp only [map_add, map_smul, h₁, h₁']
    · rwa [map_add, map_smul, map_smul]

/-! ### Cocycles of degree zero -/

theorem injective_cell_zero {m : ℕ} (μ : Cell 0 m) : Function.Injective μ := fun x y _ =>
  Fin.ext (by have := x.2; have := y.2; omega)

variable (F) in
/-- The normalized cocycles of degree `0` are all cocycles. -/
def cocyclesToNorm : SimplicialModule.Hom (cocycles F 0) (normCocycles F 0) where
  app _ := Submodule.inclusion fun _ hc =>
    ⟨fun μ hμ => absurd (injective_cell_zero μ) hμ, hc⟩
  naturality _ _ := rfl

variable (F) in
/-- The normalized cocycles are cocycles. -/
def normCocyclesTo (k : ℕ) : SimplicialModule.Hom (normCocycles F k) (cocycles F k) where
  app _ := Submodule.inclusion fun _ hc => hc.2
  naturality _ _ := rfl

/-- **The cohomology of the operations on normalized `k`-cocycles**: if the cohomology of `M` is
concentrated in degree `n`, then the cohomology of the operations is concentrated in degree
`k + n`. -/
theorem concentrated_hom_normCocycles {n : ℕ} (h : M.Concentrated n) (k : ℕ) :
    (hom (normCocycles F k) M).Concentrated (k + n) := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact (ReducedPower.Concentrated.hom_cocycles_zero h).of_iso
      (homPull (normCocyclesTo F 0) M) (homPull (cocyclesToNorm F) M) fun m φ => rfl
  | succ k ih => rw [Nat.succ_add]; exact concentrated_hom_normCocycles_succ ih

theorem concentrated_multi_normCocycles_fin (k : ℕ) {n : ℕ} (h : M.Concentrated n) (N : ℕ) :
    (multi (normCocycles F k) M (Fin N)).Concentrated (N * k + n) := by
  induction N with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact h.of_iso (ofEmpty _ M) (toEmpty _ M) fun m φ => LinearEquiv.apply_symm_apply _ _
  | succ N ih =>
    rw [show (N + 1) * k + n = k + (N * k + n) by ring]
    exact (concentrated_hom_normCocycles ih k).of_iso (uncurry _ M N) (curry _ M N)
      fun m φ => MultilinearMap.uncurry_curryLeft φ

/-- **The cohomology of the multilinear operations on normalized `k`-cocycles** is concentrated in
one degree. -/
theorem concentrated_multi_normCocycles {ι : Type} [Fintype ι] (k : ℕ) {n : ℕ}
    (h : M.Concentrated n) :
    (multi (normCocycles F k) M ι).Concentrated (Fintype.card ι * k + n) :=
  (concentrated_multi_normCocycles_fin k h _).of_iso (rename _ M (Fintype.equivFin ι).symm)
    (rename _ M (Fintype.equivFin ι)) (rename_rename_symm _)

/-! ### Joint injectivity -/

variable {I : Type*} {N : I → CosimplicialModule F} {f : ∀ i, CosimplicialModule.Hom M (N i)}

/-- The value of an operation on the constant cocycle. -/
def evalConst (M : CosimplicialModule F) :
    CosimplicialModule.Hom (hom (normCocycles F 0) M) M where
  app m := LinearMap.applyₗ ((cocyclesToNorm F).app m (constCocycle F m))
  naturality _ _ := rfl

/-- The operation with a given value on the constant cocycle. -/
def ofConst (M : CosimplicialModule F) :
    CosimplicialModule.Hom M (hom (normCocycles F 0) M) where
  app m :=
    { toFun := fun x => (LinearMap.toSpanSingleton F (M.obj m) x) ∘ₗ
        LinearMap.proj (vertex m) ∘ₗ Submodule.subtype _
      map_add' := fun x y => LinearMap.ext fun c => smul_add _ _ _
      map_smul' := fun r x => LinearMap.ext fun c => smul_comm _ _ _ }
  naturality {m n} f x := LinearMap.ext fun c => by
    change c.1 (vertex n) • M.map f x = M.map f (c.1 (f.comp (vertex m)) • x)
    rw [map_smul]
    exact congrArg (· • M.map f x)
      (cocycles_zero_const ((normCocyclesTo F 0).app n c) (f.comp (vertex m))).symm

theorem ofConst_evalConst {m : ℕ} (φ : (hom (normCocycles F 0) M).obj m) :
    (ofConst M).app m ((evalConst M).app m φ) = φ := LinearMap.ext fun c => by
  change c.1 (vertex m) • (φ : (normCocycles F 0).obj m →ₗ[F] M.obj m) _ = _
  rw [← map_smul]
  refine congrArg _ (Subtype.ext (funext fun μ => ?_))
  change c.1 (vertex m) * 1 = c.1 μ
  rw [mul_one]
  exact (cocycles_zero_const ((normCocyclesTo F 0).app m c) μ).symm

/-- **Joint injectivity passes to the operations on normalized cocycles.** -/
theorem JointlyInjective.hom_normCocycles (hf : JointlyInjective f) (k : ℕ) :
    JointlyInjective fun i => homPush (normCocycles F k) (f i) := by
  induction k with
  | zero =>
    intro m φ hφ h
    rw [← ofConst_evalConst φ]
    refine (ofConst M).app_mem_cob (hf m _ ?_ fun i => ?_)
    · rw [← CosimplicialModule.Hom.app_d, hφ, map_zero]
    · exact (evalConst (N i)).app_mem_cob (h i)
  | succ k ih =>
    intro m φ hφ h
    cases m with
    | zero => exact exactAt_hom_normCocycles_zero k M φ hφ
    | succ m =>
      obtain ⟨ψ, h₁, h₂⟩ := exists_normExtension φ hφ
      refine (mem_cob_iff_normExtension h₁).2 (ih m _ h₂ fun i => ?_)
      refine (mem_cob_iff_normExtension (φ := (homPush _ (f i)).app (m + 1) φ)
        (ψ := (homPush _ (f i)).app m ψ) ?_).1 (h i)
      rw [← CosimplicialModule.Hom.app_d, h₁]
      rfl

/-- Joint injectivity for the operations on normalized cochains, which are acyclic. -/
theorem jointlyInjective_hom_normCochains (k : ℕ) :
    JointlyInjective fun i => homPush (normCochains F k) (f i) := fun m φ hφ _ =>
  exactAt_hom_normCochains k M m φ hφ

end Shift

end TopComb.WreathPower
