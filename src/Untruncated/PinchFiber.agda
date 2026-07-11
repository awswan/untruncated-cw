{-# OPTIONS --safe --cubical #-}
{-
  Lemma 2 (fibre of the pinch): for pointed A, B,

      fib (pinch : A ∨ B → A)  ≃∙  Ω A ⋉ B

  proved with the flattening lemma applied to the wedge's defining span
  with the family  w ↦ (pinch w ≡ pt A):
    - over A the total space is a singleton (contractible);
    - over B the family is constant at Ω A;
  so the fibre is  Pushout (1 ← Ω A → Ω A × B) = Ω A ⋉ B.

  The pinch map is defined strictly (constant on the push cell), which
  makes the flattening family match definitionally up to `uaIdEquiv`,
  and gives the section  a ↦ (inl a , refl)  of the fibre family used
  by SectionFiber judgmentally.
-}
module Untruncated.PinchFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
open import Cubical.HITs.Pushout.Flattening
open import Cubical.HITs.Wedge
open import Cubical.Homotopy.Loopspace

open import Untruncated.HalfSmash

private
  variable
    ℓ ℓ' : Level

module _ (A : Pointed ℓ) (B : Pointed ℓ') where

  -- the pinch map onto the first wedge summand, strictly
  pinch : (A ⋁∙ₗ B) →∙ A
  pinch .fst (inl x) = x
  pinch .fst (inr y) = pt A
  pinch .fst (push tt i) = pt A
  pinch .snd = refl

  pinch₀ : A ⋁ B → typ A
  pinch₀ = pinch .fst

  -- the pointed fibre of the pinch
  pinchFib∙ : Pointed (ℓ-max ℓ ℓ')
  pinchFib∙ = fiber pinch₀ (pt A) , (inl (pt A) , refl)

  private
    module FL = FlatteningLemma (λ (_ : Unit) → pt A) (λ (_ : Unit) → pt B)
                  (λ x → x ≡ pt A) (λ _ → pt A ≡ pt A)
                  (λ _ → idEquiv (pt A ≡ pt A))

    familyPath : (w : A ⋁ B) → FL.E w ≡ (pinch₀ w ≡ pt A)
    familyPath (inl x) = refl
    familyPath (inr y) = refl
    familyPath (push tt i) j = uaIdEquiv {A = pt A ≡ pt A} j i

    step1 : fiber pinch₀ (pt A) ≃ Σ (A ⋁ B) FL.E
    step1 = Σ-cong-equiv-snd (λ w → pathToEquiv (sym (familyPath w)))

    eA : (Σ[ _ ∈ Unit ] (pt A ≡ pt A)) ≃ typ (Ω A)
    eA = isoToEquiv
      (iso snd (λ p → tt , p) (λ _ → refl) (λ _ → refl))

    eB : (Σ[ x ∈ typ A ] (x ≡ pt A)) ≃ Unit
    eB = isoToEquiv (iso (λ _ → tt) (λ _ → pt A , refl)
      (λ _ → refl)
      (λ (x , p) i → p (~ i) , λ j → p (~ i ∨ j)))

    eC : (Σ[ _ ∈ typ B ] (pt A ≡ pt A)) ≃ (typ (Ω A) × typ B)
    eC = isoToEquiv
      (iso (λ (y , p) → p , y) (λ (p , y) → y , p)
           (λ _ → refl) (λ _ → refl))

    step3 : Pushout FL.Σf FL.Σg ≃ typ ((Ω A) ⋉ B)
    step3 = pushoutEquiv FL.Σf FL.Σg (λ _ → tt) (λ p → p , pt B)
              eA eB eC refl refl

  pinchFib≃∙ : pinchFib∙ ≃∙ ((Ω A) ⋉ B)
  pinchFib≃∙ = compEquiv step1 (compEquiv FL.flatten step3) , refl
