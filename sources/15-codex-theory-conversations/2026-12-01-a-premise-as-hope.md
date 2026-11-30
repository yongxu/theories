# A premise as hope

This is the record of one Claude chat in the theories project, on 1 December 2026: the fork of the session that holds row MP ("Mathematics and philosophy gaps (fork)"), which holds rows MP2, MP4, MP8 and MP9. Ren's messages are quoted verbatim. The session's reading is labelled AI-written. It follows [what is not proved needs to be done](2026-12-01-what-is-not-proved-needs-to-be-done.md).

Row MP9 was proving an algebraic form of Francis and Wonham's internal model principle. The session had reported that the conclusion (the controller contains the exosystem) holds "under two premises: a regulated course exists for every way the exosystem enters the error, and plant and exosystem share no mode". Ren first asked for the two premises to be explained:

> under two premises: a regulated course exists for every way the exosystem enters the error, and plant and exosystem share no mode
>
> explain

After the explanation he wrote:

> i don't think we need premises - i think for premise 1, it is more like, hope - on the "meta/cognitive" level, it makes the system behave as if it hold this, right?
>
> so it a way, when direction/hope that there is future - the cognition of this dynamics, creates "premise", but this itself is also how a system maintains itself - maybe a wisdom? do you see where i am going?

Reading (AI-written). The session's understanding, in its own words, and how far each part has been seen:

- What he points at: the first premise is not a fact assumed about the world. It says that for every way the world may enter there is a way to go on. For a living or thinking system that is a stance toward what has not happened, and holding it is part of how the system keeps itself.
- What row MP9's Lean says in that direction (proved by the implementer, rebuilt by the session, the independent read still running when this was filed): for a loop that shares no mode with the exosystem, "a regulated course exists for every coupling" is equivalent to a property of the controller alone, with any plant (`regulates_all_iff_carries`, `CarriesInternalModel.regulates_plant`). So the premise can be carried by the system as its own structure, and need not be assumed of its situation. On a regulated course the error is zero and the controller runs by itself as a copy of the exosystem (`RegulatedCourse.intertwines`, `RegulatedCourse.generates`): there the model and the keeping are one motion. And regulation on a spanning set of couplings is regulation for all of them (`regulates_of_span_eq_top`).
- Where the Lean stops: nothing in it says that the stance produces the structure. If the structure is missing, some coupling defeats the loop, and the proof constructs it. The readiness is for every coupling of one given exosystem, not for every exosystem, and a finite controller can carry only exosystems whose minimal polynomial divides its own (`minpoly_dvd`). How a system comes to carry the model is not addressed.
- "Hope" and "a wisdom" are readings, held beside the theorems and not derived from them.
