# Lead integration notes

Bugs found by the two-browser e2e run against the real server (tests/e2e/run.cjs):

1. Battle view: a click on Auto during the opening animation of a battle sends nothing (the server already
   handed the turn to the player; the view was still animating the AI's opening 'wait' events). A second
   click after the animation works. Every action button must work, or queue, during animations.
