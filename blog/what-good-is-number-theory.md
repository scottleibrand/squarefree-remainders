# What good is number theory if you can’t count to 1?

*Draft for Scott Leibrand’s blog, written with OpenAI Codex*

Suppose I let you write the code for the shopping cart at a button store. Your job is to decide whether to display “button” or “buttons” after the number of buttons in the cart.

You could write a program that always says “buttons”, even if the customer orders just one. It would pass all 14 tests for English counts that Unicode’s conformance test generator produced for ICU 78.

I found out about this in a fairly roundabout way. I’d asked Codex to see if it could find any practical uses for the math we’d been doing to try to solve a problem posed by Paul Erdős.

## From 533 to 533rd

In [the previous post](republic-of-factors/README.md), I described an imaginary civilization whose merchants wrote numbers down as lists of their prime factors. That made it particularly easy to tell if a number was squarefree. If any prime appears more than once, the number flunks.

[Erdős problem 11](https://www.erdosproblems.com/11) asks whether, starting with any odd integer greater than 1, you can subtract one of 2, 4, 8, 16, … and get a positive squarefree number. We developed a faster way to search for numbers that take a lot of tries. That let us [check the conjecture](https://doi.org/10.5281/zenodo.25386889) through 2,196,376,850,869,726,373. The general question is still open.

Take 533. Subtract 2 and you get 531, which is divisible by 9. So that first try fails. Add 9 to the starting number and it’ll fail again for exactly the same reason. If we want to stick to odd numbers, we can go up by 18 at a time.

Now suppose the button store wants to give a prize to its 533rd customer. How do we know to write “rd”?

Well, 533 ends in 3. So does 543, and sure enough it’s the 543rd customer. We can keep adding 10 and that rule works beautifully until we get to the “613rd” customer.

Oops. The 613th customer might have something to say about that.

If you were writing tests for that code, you’d want to try at least one number ending in 13. How many other examples do you need? What if the store does business in hundreds of languages? Can you use the same list of numbers for all of them?

## How do you test the tests?

Unicode’s Common Locale Data Repository (CLDR) gives rules for choosing the grammatical form to use for counts like “three buttons” and positions like “third place”. It also gives examples. Here’s part of the [English rule for positions](https://github.com/unicode-org/conformance/blob/5527833b53f47648db1c471cae1d57c92781c23a/testgen/icu78/ordinals.xml#L98-L103).

```
n % 10 = 3 and n % 100 != 13
```

There are infinitely many numbers we could try, but for this rule we can stop at 99. At 100 we’re back where we started. That’s the same trick we used to figure out which numbers would fail the first subtraction.

Codex worked out how to do that for all the rules in CLDR releases 48 and 49, including rules that care how many decimal places you printed. In English, for instance, you’d write “1 mile” and “1.0 miles”. If your test program turns both of those numbers into the same floating point value, you’ve already lost the distinction you’re trying to test.

Then Codex deliberately broke the rules, one edit at a time. What happens if you leave out the exception for 13? Or drop one of several ways a number can qualify for a particular form?

It found [29 numbers](https://github.com/scottleibrand/cldr-plural-probes/blob/v1.0.0/OMISSIONS.md) that, written with the right decimal places, catch every one of those edits that changes an answer. They also exercise every reachable category and distinguish every pair of rules that behave differently on ordinary decimal inputs.

My favorite part is how you can tell you need all 29. To catch a program that says “13rd”, you need a number ending in 13. To catch one that says “11st”, you need a number ending in 11. No single number can do both jobs. Codex found 29 things the tests have to do, **no two of which can be done by the same input**. So even if somebody comes up with a much cleverer way of picking examples, they’ll still need at least 29 to do that particular job.

Which brings us back to the shopping cart. When Codex checked what Unicode’s [test generator](https://github.com/unicode-org/conformance/blob/5527833b53f47648db1c471cae1d57c92781c23a/testgen/generators/plurals.py#L167-L178) was actually testing, it found something much simpler. The code that read the examples required two groups of digits. It could read 10 by treating the 1 and the 0 as separate groups. It couldn’t read 1.

The English singular had exactly one example. Guess which one.

I submitted [a small fix to Unicode](https://github.com/unicode-org/conformance/pull/569). With that change, the generator produces 970 additional tests for ICU 78. They cover 86 previously untested combinations of locale, rule type and grammatical category. We left the mathematical test selection out of that pull request.

## Who gets the speedup?

While looking for ways to speed up proof checking, Codex also came across a neat shortcut for checking a particular kind of square matrix called a Hadamard matrix. Every entry is either +1 or −1. Any two different rows have to agree in exactly half the positions.

```text
+ + − −     0 0 1 1
+ − + −     0 1 0 1
            -------
       XOR  0 1 1 0
```

Write a 1 wherever there’s a minus sign. XOR the two rows and count the ones. Modern processors are very good at that.

On one machine, checking a 2,060 by 2,060 matrix that way took 20 milliseconds, down from 516 milliseconds using the existing function in the FLINT math library. Codex recommended we submit the 26× speedup.

I asked who used that function.

The only place we could find inside FLINT that called it was a test. Speeding up that test saved about a hundredth of a second per run. You can call the function from Python and Julia, but we couldn’t find anyone regularly using it to check large matrices. So we held off.

We did find [an imaging project](https://github.com/openspyrit/spyrit/blob/4037931128946f04c6508ec1dc625b353d355c32/spyrit/hadamard_matrix/create_hadamard_matrix_with_sage.py) that uses SageMath to make Hadamard matrices and export them to NumPy. [Sage does its own check](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/matrices/hadamard_matrix.py#L2334). Our FLINT change would’ve saved those folks exactly zero seconds.

But why was it taking ten seconds just to copy four million plus and minus ones?

Sage was making a list of four million individual Python objects and asking NumPy to figure out what kind of numbers they were. Codex wrote a shortcut to copy the integers directly into a NumPy array, falling back to the existing code if it came across a number too big to fit.

Here’s what happened when we timed the whole job of constructing, checking, converting and saving that matrix on a Linux server. These are medians from five runs of each version.

| How we got the numbers into NumPy | Elapsed time | Peak memory |
|---|---:|---:|
| Let Sage do it | 28.26 seconds | 1,214 MiB |
| Tell NumPy ahead of time what type to use and feed it the list | 17.85 seconds | 614 MiB |
| Let the modified Sage do it | 18.77 seconds | 302 MiB |

If you already know what’s in your matrix, you can beat our time with a few lines of Python. I liked the idea that someone who didn’t know about the workaround could get most of the benefit and use half as much memory as someone who did. So [that’s the change I submitted to SageMath](https://github.com/sagemath/sage/pull/43395).

## What did the number theory buy us?

I don’t think I could make a very convincing case that you need to study prime numbers to figure out how to copy an array. We happened to be timing all the steps involved in doing something else, and that one took a surprisingly long time.

The connection to plural rules is more direct. We’d spent a lot of time asking which numbers a whole collection of repeating patterns would miss. In the Erdős search, we wanted the smallest odd number greater than 1 for which all 15 subtractions failed. In the button store, we wanted the smallest count that would trip up a program that passed all 14 tests.

The first answer was 2,196,376,850,869,726,373.

The second was 1.
