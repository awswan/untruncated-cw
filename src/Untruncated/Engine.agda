{-# OPTIONS --safe --cubical #-}
{-
  The Engine (overview.md §2.3), specialised at Y := S¹:

      Ω (S² ∨ ΣΣX)  ⊴  Ω (ΣX ∨ S²)

  Chain (G := Ω ΣX):
    1. ΣX ⊴ ΣG (triangle identity), suspended:  ΣΣX ⊴ ΣΣG
    2. ΣΣG ≃∙ Σ(G ⋀ S¹)  (SmashS1, suspended)
    3. wedge functor:  S² ∨ ΣΣX ⊴ S² ∨ Σ(G ⋀ S¹)
    4. Splitting at Y = S¹ (ΣS¹ = S² definitionally):
       S² ∨ Σ(G ⋀ S¹) ⊴ Σ(G ⋉ S¹)
    5. Ω, then the ⋉-interchange, the pinch-fibre identification and
       the sectioned-fibration lemma:  Ω Σ(G ⋉ S¹) ⊴ Ω (ΣX ∨ S²).
-}
module Untruncated.Engine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn
open import Cubical.HITs.Pushout
open import Cubical.HITs.S1
open import Cubical.HITs.Susp
open import Cubical.HITs.Wedge
open import Cubical.HITs.SmashProduct
open import Cubical.Homotopy.Loopspace

open import Untruncated.Retract
open import Untruncated.WedgeTools
open import Untruncated.Adjunction
open import Untruncated.HalfSmash
open import Untruncated.SmashS1
open import Untruncated.SectionFiber
open import Untruncated.PinchFiber
open import Untruncated.Splitting

module _ (X : Pointed₀) where
  private
    ΣX : Pointed₀
    ΣX = Susp∙ (typ X)

    G : Pointed₀
    G = Ω ΣX

    -- steps 1-2: ΣΣX ⊴ ΣΣG ≃ Σ(G ⋀ S¹)
    step12 : Susp∙ (Susp (typ X)) ⊴ Susp∙ (typ (G ⋀∙ S₊∙ 1))
    step12 = ⊴∘≃∙ (Susp⊴ (triangle⊴ X))
      (congSuspEquiv (invEquiv (isoToEquiv (⋀S¹Iso G))) , refl)

    -- steps 3-4: S² ∨ ΣΣX ⊴ Σ(G ⋉ S¹)
    step34 : (S₊∙ 2 ⋁∙ₗ Susp∙ (Susp (typ X))) ⊴ Susp∙ (typ (G ⋉ S₊∙ 1))
    step34 = ⊴-trans (⋁⊴ step12) (splitting⊴ G (S₊∙ 1))

    -- step 5: Ω Σ(G ⋉ S¹) ⊴ Ω (ΣX ∨ S²)
    pinch₀X = pinch₀ ΣX (S₊∙ 2)

    secFib : Ω (pinchFib∙ ΣX (S₊∙ 2)) ⊴ Ω (ΣX ⋁∙ₗ S₊∙ 2)
    secFib = ⊴∘≃∙
      (sectionFiberStrict ΣX (fiber pinch₀X) (λ x → inl x , refl))
      (Ω≃∙ (invEquiv∙ (totalEquiv∙ pinch₀X (inl north) refl)))

    step5 : Ω (Susp∙ (typ (G ⋉ S₊∙ 1))) ⊴ Ω (ΣX ⋁∙ₗ S₊∙ 2)
    step5 = ≃∙∘⊴
      (Ω≃∙ (compEquiv∙ (invEquiv∙ (⋉Susp≃∙ G (S₊∙ 1)))
                       (invEquiv∙ (pinchFib≃∙ ΣX (S₊∙ 2)))))
      secFib

  engine : Ω (S₊∙ 2 ⋁∙ₗ Susp∙ (Susp (typ X))) ⊴ Ω (ΣX ⋁∙ₗ S₊∙ 2)
  engine = ⊴-trans (Ω⊴ step34) step5
