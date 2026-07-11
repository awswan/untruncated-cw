{-# OPTIONS --safe --cubical #-}
{-
  Lemma 3 (half-smash splitting): for pointed G, Y

      ΣY ∨ Σ(G ⋀ Y)  ⊴  Σ(G ⋉ Y)

  Retraction r' := (ι₁ ∘ Σpr) ⊞ (ι₂ ∘ Σc); section s' := ⟨Σσ₀ , fromΩ d⟩
  where d is the difference map d(g∧y) = η[e,y]⁻¹ ∙ η[g,y].

  The retract equation is checked with the wedge equality principle,
  transposing each summand (hatInj) and finishing with pointwise loop
  algebra in the homogeneous type Ω Σ(G ⋉ Y).  (overview.md §3.5)
-}
module Untruncated.Splitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.Wedge
open import Cubical.HITs.SmashProduct
open import Cubical.Homotopy.Loopspace

open import Untruncated.Retract
open import Untruncated.WedgeTools
open import Untruncated.Adjunction
open import Untruncated.HalfSmash

private
  variable
    ℓ ℓ' : Level

module _ (G : Pointed ℓ) (Y : Pointed ℓ') where
  private
    T∙ : Pointed (ℓ-max ℓ ℓ')
    T∙ = Susp∙ (typ (G ⋉ Y))

    W∙ : Pointed (ℓ-max ℓ ℓ')
    W∙ = Susp∙ (typ Y) ⋁∙ₗ Susp∙ (typ (G ⋀∙ Y))

    η⋉ : typ (G ⋉ Y) → typ (Ω T∙)
    η⋉ = toSusp (G ⋉ Y)

    pr₀ : typ (G ⋉ Y) → typ Y
    pr₀ = fst (⋉pr {G = G} {Y = Y})

    c₀ : typ (G ⋉ Y) → G ⋀ Y
    c₀ = fst (⋉c {G = G} {Y = Y})

    σ₀f : typ Y → typ (G ⋉ Y)
    σ₀f = fst (⋉σ₀ {G = G} {Y = Y})

    ι₁' : Susp∙ (typ Y) →∙ W∙
    ι₁' = ι₁

    ι₂' : Susp∙ (typ (G ⋀∙ Y)) →∙ W∙
    ι₂' = ι₂

    f₁ f₂ : T∙ →∙ W∙
    f₁ = ι₁' ∘∙ suspFun∙ pr₀
    f₂ = ι₂' ∘∙ suspFun∙ c₀

  -- the retraction: pinch-and-project on both summands
  r' : T∙ →∙ W∙
  r' = ⊞[ G ⋉ Y ] f₁ f₂

  private
    -- η kills the points [g, y₀] (they connect to the cone point)
    ν : (g : typ G) → η⋉ (inr (g , pt Y)) ≡ refl
    ν g = cong η⋉ (sym (push g)) ∙ rCancel (merid (inl tt))

    ie : typ (G ⋉ Y)
    ie = inr (pt G , pt Y)

    -- the difference map d : G ⋀ Y → Ω Σ(G ⋉ Y)
    pathᵣ : (y : typ Y)
          → refl ≡ sym (η⋉ (inr (pt G , y))) ∙ η⋉ (inr (pt G , y))
    pathᵣ y = sym (lCancel (η⋉ (inr (pt G , y))))

    cpath : (g : typ G) → Path (typ (G ⋉ Y)) (inr (g , pt Y)) ie
    cpath g = sym (push g) ∙ push (pt G)

    ω : (g : typ G) → sym (η⋉ ie) ∙ η⋉ (inr (g , pt Y)) ≡ refl
    ω g = cong (sym (η⋉ ie) ∙_) (cong η⋉ (cpath g)) ∙ lCancel (η⋉ ie)

    pathₗ : (g : typ G) → refl ≡ sym (η⋉ ie) ∙ η⋉ (inr (g , pt Y))
    pathₗ g = sym (ω g)

    cubeEq : ω (pt G) ≡ lCancel (η⋉ ie)
    cubeEq =
        (λ k → cong (sym (η⋉ ie) ∙_)
                 (cong η⋉ (lCancel (push (pt G)) k))
             ∙ lCancel (η⋉ ie))
      ∙ sym (lUnit (lCancel (η⋉ ie)))

    d₀ : G ⋀ Y → typ (Ω T∙)
    d₀ (inl tt) = refl
    d₀ (inr (g , y)) = sym (η⋉ (inr (pt G , y))) ∙ η⋉ (inr (g , y))
    d₀ (push (inl g) i) = pathₗ g i
    d₀ (push (inr y) i) = pathᵣ y i
    d₀ (push (push tt k) i) = cong sym cubeEq k i

    d : (G ⋀∙ Y) →∙ Ω T∙
    d = d₀ , refl

  -- the section
  s' : W∙ →∙ T∙
  s' = ∨→∙ (suspFun∙ σ₀f) (fromΩ d)

  private
    -- the smash collapses [e , y] to the basepoint
    κ⋀ : (y : typ Y) → toSusp (G ⋀∙ Y) (inr (pt G , y)) ≡ refl
    κ⋀ y = cong (toSusp (G ⋀∙ Y)) (sym (push (inr y)))
         ∙ rCancel (merid (inl tt))

    -- computing the transpose of the retraction
    chain₁ : hat {A = G ⋉ Y} f₁ ≡ Ω→ ι₁' ∘∙ (η Y ∘∙ ⋉pr)
    chain₁ = hatNat {A = G ⋉ Y} ι₁' (suspFun∙ pr₀)
           ∙ cong (λ (h : (G ⋉ Y) →∙ Ω (Susp∙ (typ Y))) → Ω→ ι₁' ∘∙ h)
                  (hatSuspFun ⋉pr)

    chain₂ : hat {A = G ⋉ Y} f₂ ≡ Ω→ ι₂' ∘∙ (η (G ⋀∙ Y) ∘∙ ⋉c)
    chain₂ = hatNat {A = G ⋉ Y} ι₂' (suspFun∙ c₀)
           ∙ cong (λ (h : (G ⋉ Y) →∙ Ω (Susp∙ (typ (G ⋀∙ Y)))) → Ω→ ι₂' ∘∙ h)
                  (hatSuspFun ⋉c)

    hatr' : (w : typ (G ⋉ Y))
          → hat {A = G ⋉ Y} r' .fst w
          ≡ Ω→ ι₁' .fst (toSusp Y (pr₀ w))
          ∙ Ω→ ι₂' .fst (toSusp (G ⋀∙ Y) (c₀ w))
    hatr' w = funExt⁻ (cong fst (hat⊞ {A = G ⋉ Y} f₁ f₂)) w
            ∙ cong₂ _∙_ (funExt⁻ (cong fst chain₁) w)
                        (funExt⁻ (cong fst chain₂) w)

    -- at [e , y] the second factor dies
    hatr'ₑ : (y : typ Y)
           → hat {A = G ⋉ Y} r' .fst (inr (pt G , y))
           ≡ Ω→ ι₁' .fst (toSusp Y y)
    hatr'ₑ y = hatr' (inr (pt G , y))
             ∙ cong (Ω→ ι₁' .fst (toSusp Y y) ∙_)
                    (cong (Ω→ ι₂' .fst) (κ⋀ y) ∙ snd (Ω→ ι₂'))
             ∙ sym (rUnit _)

    -- first summand: r' ∘ Σσ₀ transposes to hat ι₁
    branch₁ : (r' ∘∙ s') ∘∙ ι₁ ≡ id∙ W∙ ∘∙ ι₁
    branch₁ = hatInj {A = Y} {B = W∙}
      ( cong (hat {A = Y})
          (∘∙-assoc r' s' ι₁
          ∙ cong (r' ∘∙_) (∨→∙-ι₁ (suspFun∙ σ₀f) (fromΩ d)))
      ∙ hatNatDom ⋉σ₀ r'
      ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt hatr'ₑ)
      ∙ sym (cong (hat {A = Y}) (∘∙-idʳ ι₁)))

    -- second summand: pointwise check on the smash
    pointwise₂ : (g : typ G) (y : typ Y)
      → (Ω→ r' ∘∙ d) .fst (inr (g , y))
      ≡ hat {A = G ⋀∙ Y} ι₂ .fst (inr (g , y))
    pointwise₂ g y =
        Ω→pres∙ r' (sym (η⋉ (inr (pt G , y)))) (η⋉ (inr (g , y)))
      ∙ cong₂ _∙_ (cong sym (hatr'ₑ y)) (hatr' (inr (g , y)))
      ∙ assoc _ _ _
      ∙ cong (_∙ Ω→ ι₂' .fst (toSusp (G ⋀∙ Y) (inr (g , y))))
             (lCancel (Ω→ ι₁' .fst (toSusp Y y)))
      ∙ sym (lUnit _)

    branch₂ : (r' ∘∙ s') ∘∙ ι₂ ≡ id∙ W∙ ∘∙ ι₂
    branch₂ = hatInj {A = G ⋀∙ Y} {B = W∙}
      ( cong (hat {A = G ⋀∙ Y})
          (∘∙-assoc r' s' ι₂
          ∙ cong (r' ∘∙_) (∨→∙-ι₂ (suspFun∙ σ₀f) (fromΩ d)))
      ∙ hatNat r' (fromΩ d)
      ∙ cong (Ω→ r' ∘∙_) (hatβ d)
      ∙ ⋀→∙Homogeneous≡ (isHomogeneousPath _ _)
          (λ g y → pointwise₂ g y)
      ∙ sym (cong (hat {A = G ⋀∙ Y}) (∘∙-idʳ ι₂)))

  -- Lemma 3
  splitting⊴ : (Susp∙ (typ Y) ⋁∙ₗ Susp∙ (typ (G ⋀∙ Y))) ⊴ Susp∙ (typ (G ⋉ Y))
  splitting⊴ .sec = s'
  splitting⊴ .ret = r'
  splitting⊴ .isRetract = wedge∙Eq branch₁ branch₂
